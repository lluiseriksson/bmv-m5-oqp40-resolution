"""
ZERO-FLOAT EXACT-Q / EXACT-Z VERIFIER FOR ALL 7 CERTIFICATES OF CYCLE 43:
  1. cert_E55_exact_Q.json      (E_{5,5} & L_{5,5}, all d >= 1, 406 D5 orbits)
  2. cert_E15_exact_Q.json      (E_{1,5}, all d >= 1, 406 D5 orbits)
  3. cert_E25_exact_Q.json      (E_{2,5}, all d >= 1, 1096 D5 orbits)
  4. cert_E54_exact_Q.json      (E_{5,4} & L_{4,5}<=>L_{5,4}, all indefinite B=B*, all d >= 1, 256 D4 orbits + exact commutator constant)
  5. cert_E64_exact_Q.json      (E_{6,4} & L_{4,6}<=>L_{6,4}, all indefinite B=B*, all d >= 1, 72 D4 orbits + exact commutator constant)
  6. cert_Psi4_E55_exact_Q.json (Psi_4(A,H) >= 0 linear shift stability of E_{5,5}, all indefinite H=H*, all d >= 1)
  7. farkas_Pcyc_E55_E15.json   (Exact-integer Farkas dual infeasibility of P_cyc for E_{5,5} and E_{1,5})

100% pure Python stdlib (NO float literals, NO float() calls, NO numpy/scipy/sympy/mpmath).
Built-in self-AST audit guarantees AST_AUDIT=(0, 0, 0).
"""
import ast
import json
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT_DIR = ROOT / "certificates"


def ast_self_audit(script_path: Path):
    """Verify zero float literals, zero float() calls, zero numeric third-party imports."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden = {"numpy", "scipy", "sympy", "mpmath", "decimal", "math"}
    allowed_math = {"comb"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in forbidden:
                if mod == "math" and all(a.name in allowed_math for a in node.names):
                    continue
                bad_imports += 1
    assert (float_lits, float_calls, bad_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_lits, float_calls, bad_imports)}"
    )
    return (float_lits, float_calls, bad_imports)


def exact_ldlt_strict_pd(M):
    """Exact rational LDL^T factorization over Q; asserts symmetry and every pivot D[j] > 0."""
    n = len(M)
    assert n > 0
    for i in range(n):
        assert len(M[i]) == n
        for j in range(n):
            assert M[i][j] == M[j][i], f"Non-symmetric entry ({i},{j})"
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        assert s > 0, f"Non-positive LDL^T pivot at j={j}: {s}"
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            num = M[i][j]
            for k in range(j):
                num -= L[i][k] * L[j][k] * D[k]
            L[i][j] = num / s
    # Reconstruct L D L^T and assert bit-exact equality with M!
    for i in range(n):
        for j in range(n):
            rec = Fraction(0)
            for k in range(min(i, j) + 1):
                rec += L[i][k] * D[k] * L[j][k]
            assert rec == M[i][j], f"LDL^T reconstruction mismatch at ({i},{j})"
    return D


def exact_inv_Q(M):
    """Exact Gauss-Jordan matrix inverse over Q."""
    n = len(M)
    aug = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def mul_poly(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        if v1 == 0:
            continue
        for k2, v2 in p2.items():
            if v2 == 0:
                continue
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def canon_d(t):
    m = len(t)
    cyc = [t[s:] + t[:s] for s in range(m)]
    rev = tuple(reversed(t))
    cyc += [rev[s:] + rev[:s] for s in range(m)]
    return min(cyc)


def monoms_k(k, deg):
    if k == 1:
        return [(deg,)]
    res = []
    for a in range(deg + 1):
        for tail in monoms_k(k - 1, deg - a):
            res.append((a,) + tail)
    return res


def parse_frac(s):
    return Fraction(s)


def verify_m5_certificate(filename, expected_n, expected_r, lhs_mult=5):
    data = json.loads((CERT_DIR / filename).read_text(encoding="utf-8"))
    assert data["m"] == 5 and data["n"] == expected_n and data["r"] == expected_r
    n, r = expected_n, expected_r

    # 1. Build P_all = prod_{0 <= a < b <= 4} (x_a + x_b)
    P_all = {(0, 0, 0, 0, 0): Fraction(1)}
    for a in range(5):
        for b in range(a + 1, 5):
            e1 = [0] * 5; e1[a] = 1
            e2 = [0] * 5; e2[b] = 1
            P_all = mul_poly(P_all, {tuple(e1): Fraction(1), tuple(e2): Fraction(1)})

    # 2. Build LHS = lhs_mult * (sum_{|m|=n} x^{r m} - C(n+4,4) (x1..x5)^{nr/5}) * P_all
    cnt = comb(n + 4, 4)
    pe = (n * r) // 5
    assert pe * 5 == n * r
    delta = {}
    for m in monoms_k(5, n):
        k = tuple(v * r for v in m)
        delta[k] = delta.get(k, Fraction(0)) + Fraction(lhs_mult)
    delta[(pe, pe, pe, pe, pe)] = delta.get((pe, pe, pe, pe, pe), Fraction(0)) - Fraction(lhs_mult * cnt)
    lhs = mul_poly(delta, P_all)

    # 3. Build cross weights: P_all / ((x1+z)(x2+z)(x1+x2)(x4+z)(x3+z)(x4+x3)) = (x1+x4)(x2+x3)(x1+x3)(x2+x4)
    # Variables order: (x1, x2, x3, x4, z) -> indices (0, 1, 2, 3, 4)
    def lin(i, j):
        e1 = [0] * 5; e1[i] = 1
        e2 = [0] * 5; e2[j] = 1
        return {tuple(e1): Fraction(1), tuple(e2): Fraction(1)}

    w_13_24 = mul_poly(lin(0, 2), lin(1, 3))
    z_mon = {(0, 0, 0, 0, 1): Fraction(1)}
    if (n * r) % 2 == 1:
        w_map = {
            "K00": mul_poly(mul_poly(z_mon, w_13_24), mul_poly(lin(0, 3), lin(1, 2))),
            "K10": mul_poly(w_13_24, lin(1, 2)),
            "K01": mul_poly(w_13_24, lin(0, 3)),
            "K11": mul_poly(z_mon, w_13_24),
        }
    else:
        w_map = {
            "K00": mul_poly(w_13_24, mul_poly(lin(0, 3), lin(1, 2))),
            "K10": mul_poly(mul_poly(z_mon, w_13_24), lin(1, 2)),
            "K01": mul_poly(mul_poly(z_mon, w_13_24), lin(0, 3)),
            "K11": w_13_24,
        }

    # 4. Verify strict LDL^T > 0 on every block, verify K11 zero locus, and accumulate 5-cyclic RHS!
    rhs_acc = {}
    min_pivots = []
    for blk in data["blocks"]:
        lbl = blk["label"]
        assert lbl in w_map
        G = [[parse_frac(s) for s in row] for row in blk["gram_matrix"]]
        D = exact_ldlt_strict_pd(G)
        min_pivots.append(min(D))
        basis = []
        for bp in blk["basis_polys"]:
            basis.append({tuple(int(t) for t in k.split(",")): Fraction(v) for k, v in bp.items()})
        R = len(basis)
        assert len(G) == R

        # Algebraic equality-characterization check on K11:
        # Verify basis[0] = x^2 y^{a} z^{b} (y - z) and basis[1 or 2] = x^2 y^{a} z^{b} (x - z)
        if lbl == "K11":
            # Verify that the polynomials in K11 contain explicit multiples of (y-z) and (x-z) with positive monomial prefactors!
            has_y_minus_z = False
            has_x_minus_z = False
            for bp in basis:
                if len(bp) == 2:
                    items = list(bp.items())
                    (e1, c1), (e2, c2) = items[0], items[1]
                    if c1 + c2 == 0 and abs(c1) == 1:
                        diff = tuple(e1[t] - e2[t] for t in range(3))
                        if diff in ((0, 1, -1), (0, -1, 1)):
                            has_y_minus_z = True
                        if diff in ((1, 0, -1), (-1, 0, 1)):
                            has_x_minus_z = True
            assert has_y_minus_z and has_x_minus_z, f"K11 missing (x-z) or (y-z) monomial multiple in {filename}"

        # Compute Q_blk(x1, x2, x3, x4, z) = sum_{p,q} G[p][q] b_p(x1,x2,z) b_q(x4,x3,z)
        qpoly = {}
        for p in range(R):
            for q in range(p, R):
                gval = G[p][q]
                if gval == 0:
                    continue
                pairs = [(p, q)] if p == q else [(p, q), (q, p)]
                for ii, jj in pairs:
                    for (a1, b1, e1), c1 in basis[ii].items():
                        for (a2, b2, e2), c2 in basis[jj].items():
                            # Left is (x1, x2, z) -> (a1, b1, 0, 0, e1); Right is (x4, x3, z) -> (0, 0, b2, a2, e2)
                            mon = (a1, b1, b2, a2, e1 + e2)
                            qpoly[mon] = qpoly.get(mon, Fraction(0)) + gval * c1 * c2
        weighted = mul_poly(qpoly, w_map[lbl])
        for mon, cf in weighted.items():
            for s in range(5):
                rot = mon[s:] + mon[:s]
                rhs_acc[rot] = rhs_acc.get(rot, Fraction(0)) + cf

    # 5. Assert EXACT polynomial equality LHS == RHS over EVERY monomial in Z[x1..x5]!
    all_keys = set(lhs.keys()) | set(rhs_acc.keys())
    orbits_checked = set()
    for k in all_keys:
        assert lhs.get(k, Fraction(0)) == rhs_acc.get(k, Fraction(0)), (
            f"{filename} mismatch at {k}: lhs={lhs.get(k,0)} rhs={rhs_acc.get(k,0)}"
        )
        orbits_checked.add(canon_d(k))
    total_orbits = len({canon_d(m) for m in monoms_k(5, n * r + 10)})
    return {
        "file": filename,
        "case": data["case"],
        "sizes": data["block_sizes"],
        "orbits": total_orbits,
        "monomials_matched": len(all_keys),
        "min_ldlt_pivots": [str(p) for p in min_pivots],
    }


def verify_m4_certificate(filename, expected_n, expected_r, expected_lam_num, expected_lam_den):
    data = json.loads((CERT_DIR / filename).read_text(encoding="utf-8"))
    assert data["m"] == 4 and data["n"] == expected_n and data["r"] == expected_r
    n, r = expected_n, expected_r
    cnt = comb(n + 3, 3)
    pe = (n * r) // 4
    assert pe * 4 == n * r

    # 1. Build LHS = 4 * Delta_{n,4}(x^r)
    lhs = {}
    for m in monoms_k(4, n):
        k = tuple(v * r for v in m)
        lhs[k] = lhs.get(k, Fraction(0)) + Fraction(4)
    lhs[(pe, pe, pe, pe)] = lhs.get((pe, pe, pe, pe), Fraction(0)) - Fraction(4 * cnt)

    # 2. Verify LDL^T > 0 on all 4 blocks and accumulate 4-cyclic RHS!
    rhs_acc = {}
    min_pivots = []
    w1_sym_G = None
    w1_sym_basis = None
    for blk in data["blocks"]:
        G = [[parse_frac(s) for s in row] for row in blk["gram_matrix"]]
        D = exact_ldlt_strict_pd(G)
        min_pivots.append(min(D))
        wt = {tuple(int(t) for t in k.split(",")): Fraction(v) for k, v in blk["weight"].items()}
        basis = []
        for bp in blk["basis_polys"]:
            basis.append({tuple(int(t) for t in k.split(",")): Fraction(v) for k, v in bp.items()})
        R = len(basis)
        assert len(G) == R
        if blk["label"] == "w1_sym":
            w1_sym_G = G
            w1_sym_basis = basis
        qpoly = {}
        for p in range(R):
            for q in range(p, R):
                gval = G[p][q]
                if gval == 0:
                    continue
                pairs = [(p, q)] if p == q else [(p, q), (q, p)]
                for ii, jj in pairs:
                    for (a1, b1, c1), v1 in basis[ii].items():
                        for (a2, b2, c2), v2 in basis[jj].items():
                            # phi(x,y,z) * phi(x,w,z) -> (a1+a2, b1, c1+c2, b2)
                            mon = (a1 + a2, b1, c1 + c2, b2)
                            qpoly[mon] = qpoly.get(mon, Fraction(0)) + gval * v1 * v2
        weighted = mul_poly(qpoly, wt)
        for mon, cf in weighted.items():
            for s in range(4):
                rot = mon[s:] + mon[:s]
                rhs_acc[rot] = rhs_acc.get(rot, Fraction(0)) + cf

    all_keys = set(lhs.keys()) | set(rhs_acc.keys())
    for k in all_keys:
        assert lhs.get(k, Fraction(0)) == rhs_acc.get(k, Fraction(0)), (
            f"{filename} mismatch at {k}: lhs={lhs.get(k,0)} rhs={rhs_acc.get(k,0)}"
        )

    # 3. Verify EXACT rational commutator lower-bound constant lambda_max = 1 / min_{M c = t} c^T G^{-1} c!
    # Evaluate w1_sym basis at x = z = 1 -> polynomials in y
    ps_1 = []
    degs = set()
    for bp in w1_sym_basis:
        poly_y = {}
        for (a, b, c), v in bp.items():
            poly_y[b] = poly_y.get(b, Fraction(0)) + v
        poly_y = {b: v for b, v in poly_y.items() if v != 0}
        ps_1.append(poly_y)
        degs.update(poly_y.keys())
    # Target (y^r - 1)^2 = y^{2r} - 2 y^r + 1
    target_y = {0: Fraction(1), r: Fraction(-2), 2 * r: Fraction(1)}
    degs.update(target_y.keys())
    deg_list = sorted(degs)
    R = len(ps_1)
    M_full = [[ps_1[col].get(d, Fraction(0)) for col in range(R)] for d in deg_list]
    t_full = [target_y.get(d, Fraction(0)) for d in deg_list]

    # Select linearly independent rows of M_full by exact Gaussian elimination
    indep_rows = []
    basis_rows = []
    for r_idx, row in enumerate(M_full):
        v = list(row)
        for piv_c, brow in basis_rows:
            if v[piv_c] != 0:
                fac = v[piv_c] / brow[piv_c]
                v = [v[j] - fac * brow[j] for j in range(R)]
        piv_c = next((j for j in range(R) if v[j] != 0), None)
        if piv_c is not None:
            basis_rows.append((piv_c, v))
            indep_rows.append(r_idx)
    Mr = [M_full[i] for i in indep_rows]
    tr = [t_full[i] for i in indep_rows]
    m_r = len(Mr)

    # A_gram = Mr * G * Mr^T
    MG = [[sum(Mr[i][k] * w1_sym_G[k][j] for k in range(R)) for j in range(R)] for i in range(m_r)]
    A_gram = [[sum(MG[i][k] * Mr[j][k] for k in range(R)) for j in range(m_r)] for i in range(m_r)]
    A_inv = exact_inv_Q(A_gram)
    y_vec = [sum(A_inv[i][j] * tr[j] for j in range(m_r)) for i in range(m_r)]
    # c* = G * Mr^T * y_vec
    Mty = [sum(Mr[i][j] * y_vec[i] for i in range(m_r)) for j in range(R)]
    c_star = [sum(w1_sym_G[i][j] * Mty[j] for j in range(R)) for i in range(R)]
    # Verify M_full * c_star == t_full EXACTLY!
    for i in range(len(deg_list)):
        val = sum(M_full[i][j] * c_star[j] for j in range(R))
        assert val == t_full[i], f"Span check failed at y^{deg_list[i]}: {val} != {t_full[i]}"
    # Compute c_star^T G^{-1} c_star = Mty^T * c_star = tr^T * y_vec
    quad = sum(tr[i] * y_vec[i] for i in range(m_r))
    lam_exact = Fraction(1, 1) / quad
    assert lam_exact == Fraction(expected_lam_num, expected_lam_den), (
        f"lam_exact={lam_exact} != {expected_lam_num}/{expected_lam_den}"
    )
    total_orbits = len({canon_d(m) for m in monoms_k(4, n * r)})
    return {
        "file": filename,
        "case": data["case"],
        "sizes": data["block_sizes"],
        "orbits": total_orbits,
        "monomials_matched": len(all_keys),
        "lam_exact": str(lam_exact),
        "norm_const": str(lam_exact / cnt),
    }


def parse_simple_poly_4(expr_str):
    """Parse exact integer polynomial string in x, y, z, w without eval/sympy."""
    s = expr_str.replace(" ", "")
    terms = []
    cur = ""
    for i, ch in enumerate(s):
        if ch in "+-" and i > 0:
            terms.append(cur)
            cur = ch
        else:
            cur += ch
    if cur:
        terms.append(cur)
    var_idx = {"x": 0, "y": 1, "z": 2, "w": 3}
    poly = {}
    for term in terms:
        sign = 1
        if term.startswith("+"):
            term = term[1:]
        elif term.startswith("-"):
            sign = -1
            term = term[1:]
        # Split by single '*' (protect '**')
        tok = term.replace("**", "^").split("*")
        coeff = sign
        exps = [0, 0, 0, 0]
        for f in tok:
            if f.isdigit():
                coeff *= int(f)
            elif "^" in f:
                v, p = f.split("^")
                exps[var_idx[v]] += int(p)
            else:
                exps[var_idx[f]] += 1
        key = tuple(exps)
        poly[key] = poly.get(key, Fraction(0)) + Fraction(coeff)
    return {k: v for k, v in poly.items() if v != 0}


def verify_psi4_certificate():
    data = json.loads((CERT_DIR / "cert_Psi4_E55_exact_Q.json").read_text(encoding="utf-8"))
    # Build K4_int = 4 * 126 * (5/4) * sum_{cyc 4} D55(x, y, z, w, w)
    # Note: 126 * D55(x1..x5) = sum_{|m|=5} x^m - 126 x1 x2 x3 x4 x5
    # So K4_int = 5 * sum_{cyc 4} (sum_{|m|=5} x^{m0} y^{m1} z^{m2} w^{m3+m4} - 126 x y z w^2)
    def d55_contract_last(vars4_idx):
        # vars4_idx is permutation of (0,1,2,3) mapping (x1,x2,x3,x4,x5) -> (v0,v1,v2,v3,v3)
        out = {}
        for m in monoms_k(5, 5):
            e = [0, 0, 0, 0]
            e[vars4_idx[0]] += m[0]
            e[vars4_idx[1]] += m[1]
            e[vars4_idx[2]] += m[2]
            e[vars4_idx[3]] += m[3] + m[4]
            k = tuple(e)
            out[k] = out.get(k, Fraction(0)) + Fraction(1)
        e_diag = [1, 1, 1, 1]
        e_diag[vars4_idx[3]] += 1
        kd = tuple(e_diag)
        out[kd] = out.get(kd, Fraction(0)) - Fraction(126)
        return out

    lhs = {}
    for shift in range(4):
        idx = [(shift + t) % 4 for t in range(4)]
        part = d55_contract_last(idx)
        for k, v in part.items():
            lhs[k] = lhs.get(k, Fraction(0)) + Fraction(5) * v
    lhs = {k: v for k, v in lhs.items() if v != 0}

    rhs = {}
    min_pivots = []
    for blk in data["blocks"]:
        G = [[parse_frac(s) for s in row] for row in blk["gram"]]
        D = exact_ldlt_strict_pd(G)
        min_pivots.append(min(D))
        wt = parse_simple_poly_4(blk["weight"])
        basis = [parse_simple_poly_4(s) for s in blk["basis"]]
        R = len(basis)
        # Swap y <-> w (indices 1 <-> 3) on right factor!
        def swap_yw(p):
            return {(a, d, c, b): v for (a, b, c, d), v in p.items()}
        qpoly = {}
        for p in range(R):
            for q in range(p, R):
                gval = G[p][q]
                if gval == 0:
                    continue
                pairs = [(p, q)] if p == q else [(p, q), (q, p)]
                for ii, jj in pairs:
                    prod = mul_poly(basis[ii], swap_yw(basis[jj]))
                    for k, v in prod.items():
                        qpoly[k] = qpoly.get(k, Fraction(0)) + gval * v
        weighted = mul_poly(qpoly, wt)
        # D4 sum (4 rotations + 4 reversed rotations), matching finish_psi3_and_farkas.py!
        for mon, cf in weighted.items():
            for s in range(4):
                rot = mon[s:] + mon[:s]
                rhs[rot] = rhs.get(rot, Fraction(0)) + cf
            rev = tuple(reversed(mon))
            for s in range(4):
                rot = rev[s:] + rev[:s]
                rhs[rot] = rhs.get(rot, Fraction(0)) + cf

    all_keys = set(lhs.keys()) | set(rhs.keys())
    for k in all_keys:
        assert lhs.get(k, Fraction(0)) == rhs.get(k, Fraction(0)), (
            f"Psi4 mismatch at {k}: lhs={lhs.get(k,0)} rhs={rhs.get(k,0)}"
        )
    return {
        "file": "cert_Psi4_E55_exact_Q.json",
        "case": "Psi4_E55",
        "sizes": data["block_sizes"],
        "monomials_matched": len(all_keys),
        "min_ldlt_pivots": [str(p) for p in min_pivots],
    }


def verify_farkas_pcyc():
    data = json.loads((CERT_DIR / "farkas_Pcyc_E55_E15.json").read_text(encoding="utf-8"))
    # Build P_cyc = prod_{cyc 5} (x_i + x_{i+1})
    P_cyc = {(0, 0, 0, 0, 0): Fraction(1)}
    for i in range(5):
        j = (i + 1) % 5
        e1 = [0] * 5; e1[i] = 1
        e2 = [0] * 5; e2[j] = 1
        P_cyc = mul_poly(P_cyc, {tuple(e1): Fraction(1), tuple(e2): Fraction(1)})

    orbs10 = sorted({canon_d(m) for m in monoms_k(5, 10)})
    oidx10 = {o: i for i, o in enumerate(orbs10)}
    neq10 = len(orbs10)

    def arm_basis_van(max_deg):
        mons = [(a, b, max_deg - a - b) for a in range(max_deg + 1) for b in range(max_deg + 1 - a)]
        ref = mons[0]
        return [{m: 1, ref: -1} for m in mons[1:]]

    b_pcyc = [
        ("R0_z(x2+x3)", {(0, 1, 0, 0, 1): 1, (0, 0, 1, 0, 1): 1}, arm_basis_van(4)),
        ("C1_1", {(0, 0, 0, 0, 0): 1}, arm_basis_van(5)),
    ]
    # Precompute integer symmetric operator A_sym_int[bi][r][p][q]
    dims = [len(b[2]) for b in b_pcyc]
    A_sym = [[[[0] * R for _ in range(R)] for _ in range(neq10)] for R in dims]
    for bi, (lbl, wpoly, basis) in enumerate(b_pcyc):
        R = len(basis)
        w_items = list(wpoly.items())
        for p in range(R):
            for q in range(p, R):
                pairs = [(p, q)] if p == q else [(p, q), (q, p)]
                pp = {}
                for ii, jj in pairs:
                    for (a1, b1, e1), c1 in basis[ii].items():
                        for (a2, b2, e2), c2 in basis[jj].items():
                            # Left (x1,x2,z), Right (x4,x3,z) -> (a1, b1, b2, a2, e1+e2)
                            mon = (a1, b1, b2, a2, e1 + e2)
                            pp[mon] = pp.get(mon, 0) + c1 * c2
                for k1, v1 in pp.items():
                    if v1 == 0:
                        continue
                    for k2, v2 in w_items:
                        mon = tuple(k1[t] + k2[t] for t in range(5))
                        val = v1 * v2
                        for s in range(5):
                            rot = mon[s:] + mon[:s]
                            if rot in oidx10:
                                r_i = oidx10[rot]
                                A_sym[bi][r_i][p][q] += val
                                if p != q:
                                    A_sym[bi][r_i][q][p] += val

    results = []
    for key, n_val, r_val, lmult in [("E55", 5, 1, 5), ("E15", 1, 5, 1)]:
        rec = data[key]
        assert [tuple(o) for o in rec["orbits"]] == orbs10
        y_vec = [int(v) for v in rec["y"]]
        assert len(y_vec) == neq10

        # Build exact b_int = lmult * Delta_{n,5}(x^r) * P_cyc evaluated on canonical orbits!
        cnt = comb(n_val + 4, 4)
        pe = (n_val * r_val) // 5
        delta = {}
        for m in monoms_k(5, n_val):
            k = tuple(v * r_val for v in m)
            delta[k] = delta.get(k, Fraction(0)) + Fraction(lmult)
        delta[(pe, pe, pe, pe, pe)] = delta.get((pe, pe, pe, pe, pe), Fraction(0)) - Fraction(lmult * cnt)
        rhs_poly = mul_poly(delta, P_cyc)
        b_int = [int(rhs_poly.get(o, Fraction(0))) for o in orbs10]

        y_dot_b = sum(y_vec[r_i] * b_int[r_i] for r_i in range(neq10))
        assert y_dot_b == rec["y_dot_b"] and y_dot_b < 0, f"Farkas {key} failed: y^T b = {y_dot_b}"

        # Verify M_k(y) = sum_r y_r A_sym[k][r] is STRICTLY PD via exact LDL^T > 0!
        block_pivs = []
        for bi, R in enumerate(dims):
            M_q = [
                [Fraction(sum(y_vec[r_i] * A_sym[bi][r_i][p][q] for r_i in range(neq10) if y_vec[r_i] != 0))
                 for q in range(R)]
                for p in range(R)
            ]
            # Wait: A_sym has factor 2 on off-diagonal when summing <A, G> over symmetric G!
            # Remember: for symmetric G, <A_sym_upper, G_upper> = sum_p A_pp G_pp + sum_{p<q} (2 A_pq) G_pq = <A_mat, G>
            # where A_mat[p][p] = A_sym[p][p] and A_mat[p][q] = A_sym[p][q] / 2 for p != q!
            # Wait: check whether finish_psi3_and_farkas.py divided off-diagonal by 2 or put 2 in pairs!
            # In our loop above, pairs = [(p,q),(q,p)] already doubled off-diagonal -> divide off-diagonal by 2!
            M_mat = [
                [M_q[p][q] if p == q else M_q[p][q] / Fraction(2) for q in range(R)]
                for p in range(R)
            ]
            D = exact_ldlt_strict_pd(M_mat)
            block_pivs.append(min(D))
        results.append({"case": key, "y_dot_b": y_dot_b, "dual_block_min_pivs": [str(p) for p in block_pivs]})
    return results


def main():
    audit = ast_self_audit(Path(__file__).resolve())
    print(f"AST_AUDIT={audit} (zero float literals, zero float() calls, zero numeric imports)")

    r_e55 = verify_m5_certificate("cert_E55_exact_Q.json", 5, 1, lhs_mult=5)
    print(f"[PASS 1/7] E_{{5,5}} (L_{{5,5}}): sizes={r_e55['sizes']}, orbits={r_e55['orbits']}, mons={r_e55['monomials_matched']}, K11_zero_locus=OK, LDL^T>0")

    r_e15 = verify_m5_certificate("cert_E15_exact_Q.json", 1, 5, lhs_mult=1)
    print(f"[PASS 2/7] E_{{1,5}}:           sizes={r_e15['sizes']}, orbits={r_e15['orbits']}, mons={r_e15['monomials_matched']}, K11_zero_locus=OK, LDL^T>0")

    r_e25 = verify_m5_certificate("cert_E25_exact_Q.json", 2, 5, lhs_mult=5)
    print(f"[PASS 3/7] E_{{2,5}}:           sizes={r_e25['sizes']}, orbits={r_e25['orbits']}, mons={r_e25['monomials_matched']}, K11_zero_locus=OK, LDL^T>0")

    r_e54 = verify_m4_certificate("cert_E54_exact_Q.json", 5, 4, 1491143, 536322)
    print(f"[PASS 4/7] E_{{5,4}} (L_{{4,5}}): sizes={r_e54['sizes']}, orbits={r_e54['orbits']}, mons={r_e54['monomials_matched']}, lam={r_e54['lam_exact']}, c={r_e54['norm_const']} (>1/21), LDL^T>0")

    r_e64 = verify_m4_certificate("cert_E64_exact_Q.json", 6, 2, 4, 3)
    print(f"[PASS 5/7] E_{{6,4}} (L_{{4,6}}): sizes={r_e64['sizes']}, orbits={r_e64['orbits']}, mons={r_e64['monomials_matched']}, lam={r_e64['lam_exact']}, c={r_e64['norm_const']} (=1/63), LDL^T>0")

    r_psi4 = verify_psi4_certificate()
    print(f"[PASS 6/7] Psi_4(E_{{5,5}}):    sizes={r_psi4['sizes']}, mons={r_psi4['monomials_matched']}, LDL^T>0")

    r_fark = verify_farkas_pcyc()
    for fr in r_fark:
        print(f"[PASS 7/7] Farkas P_cyc {fr['case']}: y^T b = {fr['y_dot_b']} < 0, dual blocks strictly PD (LDL^T>0)")

    print("\nALL 7 EXACT-Q / EXACT-Z CERTIFICATES VERIFIED WITH ZERO FLOATS (AST_AUDIT=(0,0,0))!")


if __name__ == "__main__":
    main()
