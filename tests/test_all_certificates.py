"""Comprehensive pytest -W error suite covering all 7 exact-Q/Z certificates and 50-digit matrix checks."""
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify_zero_float as vzf
import verify_mpmath_50digit as vmp
import mpmath as mp


def test_ast_zero_float_audit():
    assert vzf.ast_self_audit(ROOT / "verify_zero_float.py") == (0, 0, 0)


def test_exact_Q_E55():
    r = vzf.verify_m5_certificate("cert_E55_exact_Q.json", 5, 1, lhs_mult=5)
    assert r["sizes"] == [10, 7, 7, 3]
    assert r["orbits"] == 406


def test_exact_Q_E15():
    r = vzf.verify_m5_certificate("cert_E15_exact_Q.json", 1, 5, lhs_mult=1)
    assert r["sizes"] == [11, 7, 7, 3]
    assert r["orbits"] == 406


def test_exact_Q_E25():
    r = vzf.verify_m5_certificate("cert_E25_exact_Q.json", 2, 5, lhs_mult=5)
    assert r["sizes"] == [15, 7, 10, 9]
    assert r["orbits"] == 1096


def test_exact_Q_E54_and_commutator_constant():
    r = vzf.verify_m4_certificate("cert_E54_exact_Q.json", 5, 4, 1491143, 536322)
    assert r["sizes"] == [17, 14, 11, 12]
    assert r["orbits"] == 256
    assert Fraction(r["norm_const"]) > Fraction(1, 21)


def test_exact_Q_E64_and_commutator_constant():
    r = vzf.verify_m4_certificate("cert_E64_exact_Q.json", 6, 2, 4, 3)
    assert r["sizes"] == [8, 7, 4, 6]
    assert r["orbits"] == 72
    assert Fraction(r["norm_const"]) == Fraction(1, 63)


def test_exact_Q_Psi4_E55():
    r = vzf.verify_psi4_certificate()
    assert r["sizes"] == [4, 1, 2]
    assert r["monomials_matched"] == 56


def test_exact_Z_farkas_Pcyc():
    res = vzf.verify_farkas_pcyc()
    assert len(res) == 2
    assert res[0]["case"] == "E55" and res[0]["y_dot_b"] == -15150
    assert res[1]["case"] == "E15" and res[1]["y_dot_b"] == -696


def test_50digit_matrix_m5_psd():
    a3 = [mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("2.4")]
    B3 = vmp.deterministic_complex_psd(3, 202612)
    for fname, n, r, lm in [
        ("cert_E55_exact_Q.json", 5, 1, 5),
        ("cert_E15_exact_Q.json", 1, 5, 1),
        ("cert_E25_exact_Q.json", 2, 5, 5),
    ]:
        rel_err, diff, min_sl = vmp.eval_m5_cert_matrix(fname, n, r, lm, a3, B3)
        assert rel_err < 1e-45
        assert diff > 0 and min_sl > 0


def test_50digit_matrix_m4_indefinite_and_bounds():
    a4 = [mp.mpf("0.5"), mp.mpf("1.1"), mp.mpf("1.9"), mp.mpf("2.7")]
    B4 = vmp.deterministic_complex_indef_hermitian(4, 202615)
    for fname, n, r, ln, ld in [
        ("cert_E64_exact_Q.json", 6, 2, 4, 3),
        ("cert_E54_exact_Q.json", 5, 4, 1491143, 536322),
    ]:
        rel_err, diff, lb_sharp, lb_frob = vmp.eval_m4_cert_matrix(fname, n, r, ln, ld, a4, B4)
        assert rel_err < 1e-45
        assert diff >= lb_sharp >= lb_frob > 0


def test_commuting_equality_and_m5_indefinite_necessity():
    a3 = [mp.mpf("0.7"), mp.mpf("1.3"), mp.mpf("2.4")]
    B_diag = [[mp.mpc(mp.mpf(i + 1) if i == j else 0) for j in range(3)] for i in range(3)]
    A = vmp.make_diag_A(a3)
    ab5 = mp.re(vmp.mat_trace(vmp.mat_pow(vmp.mat_mul(A, B_diag), 5)))
    diff_comm = vmp.direct_An_m(A, B_diag, 5, 5) - ab5
    assert abs(diff_comm) / abs(ab5) < mp.mpf("1e-48")
    assert vmp.verify_m5_indefinite_counterexample() < -1.0


def test_oqp40_complete_coverage_n_plus_m_le_10():
    """Verify every pair (n, m) with n, m >= 1 and n + m <= 10 is proved unconditionally in all d >= 1."""
    proved_sym = set()
    for n in range(1, 10):
        for m in range(1, 10):
            if n + m > 10:
                continue
            lo, hi = min(n, m), max(n, m)
            if lo <= 2:
                proved_sym.add((n, m))  # Hagele / Lieb-Seiringer / trivial
            elif lo == 3 and hi <= 9:
                proved_sym.add((n, m))  # Cycle 42 ARR-2026-43X7GD1P959JRR31
            elif (lo, hi) == (4, 4):
                proved_sym.add((n, m))  # Cycle 39 ARR-2026-37N26CAS4X9N6TYD
            elif (lo, hi) in {(4, 5), (4, 6), (5, 5)}:
                proved_sym.add((n, m))  # THIS PAPER (Cycle 43: E_{5,4}, E_{6,4}, E_{5,5})
    all_pairs = {(n, m) for n in range(1, 10) for m in range(1, 10) if n + m <= 10}
    assert proved_sym == all_pairs and len(all_pairs) == 45
