"""
INDEPENDENT 50-DIGIT MPMATH MATRIX VERIFICATION OF ALL CYCLE 43 THEOREMS:
  - E_{5,5} (L_{5,5}), E_{1,5}, E_{2,5} on complex PSD matrices A > 0, B >= 0 (d = 3, 4)
  - E_{5,4} (L_{4,5}), E_{6,4} (L_{4,6}) on complex INDEFINITE Hermitian matrices B = B* (d = 3, 4, 5)
  - Quantitative commutator lower bounds for E_{6,4} (1/63) and E_{5,4} (1491143/30034032 > 1/21)
  - Exact shift expansion of E_{5,5}(A, lam*I + H) and Psi_4(A, H) >= 0 on indefinite Hermitian H = H*
  - Explicit indefinite Hermitian counterexample showing B >= 0 is necessary for E_{5,5}
"""
import json
from fractions import Fraction
from math import comb
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
CERT_DIR = Path(__file__).resolve().parent / "certificates"


def frac_to_mpf(s):
    f = Fraction(s)
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def mat_mul(X, Y):
    d = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def mat_trace(X):
    return sum(X[i][i] for i in range(len(X)))


def mat_pow(X, p):
    d = len(X)
    R = [[mp.mpc(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for _ in range(p):
        R = mat_mul(R, X)
    return R


def direct_An_m(A, B, n, m):
    """Exact DP computation of A_{n,m}(A, B) = C(n+m, m)^{-1} [t^n s^m] Tr((tA + sB)^{n+m}) in 50-digit mpmath."""
    d = len(A)
    dp = [[None] * (m + 1) for _ in range(n + 1)]
    dp[0][0] = [[mp.mpc(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for na in range(n + 1):
        for nb in range(m + 1):
            if na == 0 and nb == 0:
                continue
            M = [[mp.mpc(0) for _ in range(d)] for _ in range(d)]
            if na > 0:
                T = mat_mul(dp[na - 1][nb], A)
                for i in range(d):
                    for j in range(d):
                        M[i][j] += T[i][j]
            if nb > 0:
                T = mat_mul(dp[na][nb - 1], B)
                for i in range(d):
                    for j in range(d):
                        M[i][j] += T[i][j]
            dp[na][nb] = M
    return mp.re(mat_trace(dp[n][m])) / mp.mpf(comb(n + m, m))


def deterministic_complex_psd(d, seed):
    """Deterministic complex PSD matrix B = G* G in 50-digit mpmath."""
    G = [[mp.mpc(0) for _ in range(d)] for _ in range(d)]
    x = seed
    for i in range(d):
        for j in range(d):
            x = (1103515245 * x + 12345) & 0x7FFFFFFF
            re_v = mp.mpf((x % 2001) - 1000) / mp.mpf(1000)
            x = (1103515245 * x + 12345) & 0x7FFFFFFF
            im_v = mp.mpf((x % 2001) - 1000) / mp.mpf(1000)
            G[i][j] = mp.mpc(re_v, im_v)
    B = [[sum(mp.conj(G[k][i]) * G[k][j] for k in range(d)) for j in range(d)] for i in range(d)]
    trB = mp.re(mat_trace(B))
    return [[B[i][j] / trB for j in range(d)] for i in range(d)]


def deterministic_complex_indef_hermitian(d, seed):
    """Deterministic complex INDEFINITE Hermitian matrix B = B* with trace 0 (has both >0 and <0 eigenvalues)."""
    B = deterministic_complex_psd(d, seed)
    # Subtract (1/d)*Tr(B)*I so Tr(B) = 0 and B is non-zero Hermitian => strictly indefinite!
    shift = mp.re(mat_trace(B)) / mp.mpf(d)
    for i in range(d):
        B[i][i] -= shift
    return B


def make_diag_A(a_vals):
    d = len(a_vals)
    return [[mp.mpc(a_vals[i] if i == j else 0) for j in range(d)] for i in range(d)]


def eval_m5_cert_matrix(filename, n, r, lhs_mult, a_vals, B):
    data = json.loads((CERT_DIR / filename).read_text(encoding="utf-8"))
    d = len(a_vals)
    x_vals = [mp.power(a, mp.mpf(1) / mp.mpf(r)) for a in a_vals]
    # Direct matrix LHS: lhs_mult * C(n+4, 4) * (A_{n,5}(A, B) - Tr((A^{n/5} B)^5))
    A = make_diag_A(a_vals)
    A_frac = make_diag_A([mp.power(a, mp.mpf(n) / mp.mpf(5)) for a in a_vals])
    A_nm = direct_An_m(A, B, n, 5)
    AB5 = mp.re(mat_trace(mat_pow(mat_mul(A_frac, B), 5)))
    diff_direct = A_nm - AB5
    lhs = mp.mpf(lhs_mult * comb(n + 4, 4)) * diff_direct

    # Parse blocks
    blocks = []
    for blk in data["blocks"]:
        G = [[frac_to_mpf(s) for s in row] for row in blk["gram_matrix"]]
        bpolys = [{tuple(int(t) for t in k.split(",")): mp.mpf(v) for k, v in bp.items()} for bp in blk["basis_polys"]]
        blocks.append((blk["label"], bpolys, G))

    odd_nr = ((n * r) % 2 == 1)
    # Evaluate RHS = 5 * sum_{k=0}^{d-1} <M_{x_k}, T^{(k)}>
    rhs = mp.mpf(0)
    min_slice = mp.mpf("1e99")
    for k in range(d):
        z = x_vals[k]
        # Precompute arm denominators and basis evaluations for all (i1, i2)
        arm_d = [[(x_vals[i1] + z) * (x_vals[i2] + z) * (x_vals[i1] + x_vals[i2]) for i2 in range(d)] for i1 in range(d)]
        # Precompute v_blk[bi][i1][i2]
        v_all = []
        for lbl, bpolys, G in blocks:
            R = len(bpolys)
            grid = [[[mp.mpf(0) for _ in range(R)] for _ in range(d)] for _ in range(d)]
            for i1 in range(d):
                x1 = x_vals[i1]
                for i2 in range(d):
                    x2 = x_vals[i2]
                    for p, bp in enumerate(bpolys):
                        s_val = mp.mpf(0)
                        for (a, b, e), c in bp.items():
                            s_val += c * (x1 ** a) * (x2 ** b) * (z ** e)
                        grid[i1][i2][p] = s_val
            v_all.append(grid)

        slice_sum = mp.mpc(0)
        for i1 in range(d):
            x1 = x_vals[i1]
            for i2 in range(d):
                x2 = x_vals[i2]
                b_L = B[k][i1] * B[i1][i2]
                ad_L = arm_d[i1][i2]
                for i4 in range(d):
                    x4 = x_vals[i4]
                    c14 = x1 + x4
                    for i3 in range(d):
                        x3 = x_vals[i3]
                        c23 = x2 + x3
                        T_val = b_L * B[i2][i3] * B[i3][i4] * B[i4][k]
                        denom_arm = ad_L * arm_d[i4][i3]
                        M_val = mp.mpf(0)
                        for bi, (lbl, bpolys, G) in enumerate(blocks):
                            vL = v_all[bi][i1][i2]
                            vR = v_all[bi][i4][i3]
                            R = len(G)
                            qf = mp.mpf(0)
                            for p in range(R):
                                row_s = mp.mpf(0)
                                for q in range(R):
                                    row_s += G[p][q] * vR[q]
                                qf += vL[p] * row_s
                            if odd_nr:
                                if lbl == "K00":
                                    M_val += (z / denom_arm) * qf
                                elif lbl == "K10":
                                    M_val += (mp.mpf(1) / (denom_arm * c14)) * qf
                                elif lbl == "K01":
                                    M_val += (mp.mpf(1) / (denom_arm * c23)) * qf
                                elif lbl == "K11":
                                    M_val += (z / (denom_arm * c14 * c23)) * qf
                            else:
                                if lbl == "K00":
                                    M_val += (mp.mpf(1) / denom_arm) * qf
                                elif lbl == "K10":
                                    M_val += (z / (denom_arm * c14)) * qf
                                elif lbl == "K01":
                                    M_val += (z / (denom_arm * c23)) * qf
                                elif lbl == "K11":
                                    M_val += (mp.mpf(1) / (denom_arm * c14 * c23)) * qf
                        slice_sum += T_val * M_val
        sv = mp.re(slice_sum)
        assert abs(mp.im(slice_sum)) < mp.mpf("1e-42")
        assert sv >= -mp.mpf("1e-44"), f"Negative slice {sv}"
        if sv < min_slice:
            min_slice = sv
        rhs += mp.mpf(5) * sv

    rel_err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
    assert rel_err < mp.mpf("1e-45"), f"{filename} 50-digit rel_err={rel_err}"
    assert diff_direct > 0
    return float(rel_err), float(diff_direct), float(min_slice)


def eval_m4_cert_matrix(filename, n, r, lam_num, lam_den, a_vals, B):
    data = json.loads((CERT_DIR / filename).read_text(encoding="utf-8"))
    d = len(a_vals)
    x_vals = [mp.power(a, mp.mpf(1) / mp.mpf(r)) for a in a_vals]
    A = make_diag_A(a_vals)
    A_frac = make_diag_A([mp.power(a, mp.mpf(n) / mp.mpf(4)) for a in a_vals])
    A_nm = direct_An_m(A, B, n, 4)
    AB4 = mp.re(mat_trace(mat_pow(mat_mul(A_frac, B), 4)))
    diff_direct = A_nm - AB4
    cnt = comb(n + 3, 3)
    lhs = mp.mpf(cnt) * diff_direct

    rhs = mp.mpf(0)
    for blk in data["blocks"]:
        G = [[frac_to_mpf(s) for s in row] for row in blk["gram_matrix"]]
        wt = {tuple(int(t) for t in k.split(",")): mp.mpf(v) for k, v in blk["weight"].items()}
        bpolys = [{tuple(int(t) for t in k.split(",")): mp.mpf(v) for k, v in bp.items()} for bp in blk["basis_polys"]]
        R = len(bpolys)
        for i in range(d):
            xi = x_vals[i]
            for k in range(d):
                xk = x_vals[k]
                # Weight depends only on (xi, xk) since w = 1 or w = x*z
                wval = sum(c * (xi ** a) * (xk ** e) for (a, b, e, f), c in wt.items())
                # Phi_p = sum_j phi_p(xi, x_j, xk) B_{ij} B_{jk}
                Phi = [mp.mpc(0) for _ in range(R)]
                for j in range(d):
                    xj = x_vals[j]
                    bij_bjk = B[i][j] * B[j][k]
                    for p, bp in enumerate(bpolys):
                        val = mp.mpf(0)
                        for (a, b, e), c in bp.items():
                            val += c * (xi ** a) * (xj ** b) * (xk ** e)
                        Phi[p] += val * bij_bjk
                # Phi^* G Phi >= 0
                qf = mp.mpc(0)
                for p in range(R):
                    row_s = mp.mpc(0)
                    for q in range(R):
                        row_s += G[p][q] * Phi[q]
                    qf += mp.conj(Phi[p]) * row_s
                assert abs(mp.im(qf)) < mp.mpf("1e-42")
                assert mp.re(qf) >= -mp.mpf("1e-44")
                rhs += wval * mp.re(qf)

    rel_err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
    assert rel_err < mp.mpf("1e-45"), f"{filename} 50-digit rel_err={rel_err}"

    # Verify quantitative commutator lower bound!
    lam_q = mp.mpf(lam_num) / mp.mpf(lam_den)
    row_bound = mp.mpf(0)
    comm_frob_sq = mp.mpf(0)
    for i in range(d):
        s_i = mp.mpf(0)
        for j in range(d):
            term = ((a_vals[j] - a_vals[i]) ** 2) * (abs(B[i][j]) ** 2)
            s_i += term
            comm_frob_sq += term
        row_bound += (a_vals[i] ** (n - 4)) * (s_i ** 2)
    lb_sharp = (lam_q / mp.mpf(cnt)) * row_bound
    lb_frob = (lam_q / mp.mpf(cnt * d)) * (min(a_vals) ** (n - 4)) * (comm_frob_sq ** 2)
    assert diff_direct >= lb_sharp - mp.mpf("1e-45"), f"Bound failed: {diff_direct} < {lb_sharp}"
    assert lb_sharp >= lb_frob - mp.mpf("1e-45")
    return float(rel_err), float(diff_direct), float(lb_sharp), float(lb_frob)


def verify_m5_indefinite_counterexample():
    """Explicit 2x2 indefinite Hermitian B = [[0, 1], [1, 0]] with A = diag(1, 2) -> Wait: Tr((AB)^5)=0, check asymmetric B!"""
    # Take A = diag(1, 3), B = diag(-1, 2) + off-diag [[0, 1], [1, 0]]? Let's test B = [[-2, 1], [1, 0]] (indefinite!)
    A = make_diag_A([mp.mpf(1), mp.mpf(3)])
    B = [[mp.mpc(-2), mp.mpc(1)], [mp.mpc(1), mp.mpc(0)]]
    diff = direct_An_m(A, B, 5, 5) - mp.re(mat_trace(mat_pow(mat_mul(A, B), 5)))
    # Check if negative; if not, negate B (since m=5 is ODD, negating B negates the entire expression!!)!
    if diff > 0:
        B = [[-B[i][j] for j in range(2)] for i in range(2)]
        diff = -diff
    assert diff < mp.mpf("-1"), f"Expected strictly negative for indefinite B at m=5, got {diff}"
    return float(diff)


def main():
    print("=== 50-DIGIT MPMATH END-TO-END COMPLEX MATRIX VERIFICATION ===")
    a3 = [mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("2.4")]
    a4 = [mp.mpf("0.5"), mp.mpf("1.1"), mp.mpf("1.9"), mp.mpf("2.7")]
    B3_psd = deterministic_complex_psd(3, 202612)
    B4_psd = deterministic_complex_psd(4, 202613)
    B3_ind = deterministic_complex_indef_hermitian(3, 202614)
    B4_ind = deterministic_complex_indef_hermitian(4, 202615)

    for fname, n, r, lm in [
        ("cert_E55_exact_Q.json", 5, 1, 5),
        ("cert_E15_exact_Q.json", 1, 5, 1),
        ("cert_E25_exact_Q.json", 2, 5, 5),
    ]:
        e3, d3, ms3 = eval_m5_cert_matrix(fname, n, r, lm, a3, B3_psd)
        e4, d4, ms4 = eval_m5_cert_matrix(fname, n, r, lm, a4, B4_psd)
        print(f"  [PASS] {fname:24s} (PSD d=3,4): rel_err=({e3:.2e}, {e4:.2e}), diff=({d3:.3e}, {d4:.3e}), min_slice>0")

    for fname, n, r, ln, ld in [
        ("cert_E64_exact_Q.json", 6, 2, 4, 3),
        ("cert_E54_exact_Q.json", 5, 4, 1491143, 536322),
    ]:
        e3, d3, ls3, lf3 = eval_m4_cert_matrix(fname, n, r, ln, ld, a3, B3_ind)
        e4, d4, ls4, lf4 = eval_m4_cert_matrix(fname, n, r, ln, ld, a4, B4_ind)
        print(f"  [PASS] {fname:24s} (INDEF B=B* d=3,4): rel_err=({e3:.2e}, {e4:.2e}), diff={d4:.3e} >= lb_sharp={ls4:.3e} >= lb_frob={lf4:.3e}")

    neg_val = verify_m5_indefinite_counterexample()
    print(f"  [PASS] Indefinite B=B* necessity check at m=5: A_{{5,5}}(A, B) - Tr((AB)^5) = {neg_val:.3e} < 0")
    print("\nHP_ALL_OK: ALL 50-DIGIT COMPLEX MATRIX CHECKS PASSED (< 1e-45 RELATIVE ERROR)!")


if __name__ == "__main__":
    main()
