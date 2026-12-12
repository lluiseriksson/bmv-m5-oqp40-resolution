# Tensor–Hadamard Schur-Slice Proofs of Hägele's $E_{5,5}, E_{1,5}, E_{2,5}$ and Complete All-Dimension Resolution of Open Quantum Problem #40 for $n+m \le 10$

Exact-$\mathbb{Q}$ / exact-$\mathbb{Z}$ certificates, zero-float stdlib Python verifier, 50-digit `mpmath` complex matrix verifier, `pytest -W error` suite, and standalone `Init`-only Lean 4.36.0 mechanization (`38` audited theorems, axioms strictly within `{propext, Quot.sound}`, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`).

## Theorems Verified
1. **Universal Tensor–Hadamard Schur-Slice Reduction (odd $m = 2\ell+1$)** (`lean/BMVm5OQP40/Core.lean`).
2. **First All-Dimension $m = 5$ Cases ($B \succeq 0$, all $d \ge 1$):**
   - `certificates/cert_E55_exact_Q.json` ($E_{5,5} \implies L_{5,5}$, Cha–Lee parameter, 406 $D_5$-orbits, 2,416 monomials, sizes `[10, 7, 7, 3]`, max denom `240`).
   - `certificates/cert_E15_exact_Q.json` ($E_{1,5}$, 406 $D_5$-orbits, 2,266 monomials, sizes `[11, 7, 7, 3]`, max denom `400`).
   - `certificates/cert_E25_exact_Q.json` ($E_{2,5}$, 1,096 $D_5$-orbits, 6,346 monomials, sizes `[15, 7, 10, 9]`, max denom `8`).
3. **Exact-Integer Farkas Infeasibility of the Two-Block $P_{\text{cyc}}$ Ansatz:**
   - `certificates/farkas_Pcyc_E55_E15.json` ($y^\top b = -15150 < 0$ for $E_{5,5}$, $y^\top b = -696 < 0$ for $E_{1,5}$, dual blocks strictly PD).
4. **Completion of Open Quantum Problem #40 for ALL $n + m \le 10$ (all indefinite Hermitian $B = B^*$, all $d \ge 1$):**
   - `certificates/cert_E54_exact_Q.json` ($E_{5,4} \implies L_{4,5}$, 256 $D_4$-orbits, 419 monomials, sizes `[17, 14, 11, 12]`, max denom `40`, commutator constant $1491143/30034032 > 1/21$).
   - `certificates/cert_E64_exact_Q.json` ($E_{6,4} \implies L_{4,6}$, 72 $D_4$-orbits, 165 monomials, sizes `[8, 7, 4, 6]`, max denom `8`, commutator constant $1/63$).
5. **Shift Expansion Linear Indefinite Stability $\Psi_4(A, H) \ge 0$ of $E_{5,5}$:**
   - `certificates/cert_Psi4_E55_exact_Q.json` (56 monomials, sizes `[4, 1, 2]`, max denom `4`).

## Reproduce All Four Verification Pillars
```bash
# 1. Pure-stdlib zero-float exact-Q / exact-Z verifier (AST_AUDIT=(0,0,0))
python3 verify_zero_float.py

# 2. Independent 50-digit mpmath complex PSD & indefinite Hermitian matrix verifier
python3 verify_mpmath_50digit.py

# 3. Pytest suite with warnings as errors
pytest -W error tests/

# 4. Standalone Init-only Lean 4.36.0 kernel verification (-DwarningAsError=true)
cd lean && lake build && lake env lean BMVm5OQP40/AuditAxioms.lean
```
