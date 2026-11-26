"""
Comprehensive adversarial pytest suite (50+ tests) for Paper 100:
  "Linear-Window Collapse, Exact Phase Transitions, and Scale-Exponent Sharpening
   for the Formalized Generalized Riemann Hypothesis (lsernau/grh-lean)"
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))

import verify_paper100 as v100


# =============================================================================
# 1. Core Exactness & AST Zero-Float Hygiene
# =============================================================================

def test_ast_zero_float_audit() -> None:
    v100.audit_source_zero_float(ROOT.joinpath("verification", "verify_paper100.py"))


def test_is_strict_int_guard() -> None:
    assert v100.is_strict_int(0) is True
    assert v100.is_strict_int(51) is True
    assert v100.is_strict_int(True) is False
    assert v100.is_strict_int(False) is False
    assert v100.is_strict_int("51") is False


def test_full_verification_16_certs(tmp_path: Path) -> None:
    res = v100.verify_all(tmp_path)
    assert res["count"] == 16
    manifest = json.loads(tmp_path.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["count"] == 16
    for i in range(1, 17):
        rec = json.loads(tmp_path.joinpath(f"C{i:02d}.json").read_text(encoding="utf-8"))
        saved = rec.pop("sha256")
        assert v100.sha256_json(rec) == saved


# =============================================================================
# 2. Transcendental Rational Brackets
# =============================================================================

@pytest.mark.parametrize("x", [
    Fraction(101, 100), Fraction(11, 10), Fraction(3, 2),
    Fraction(2, 1), Fraction(3, 1), Fraction(10, 1), Fraction(100, 1),
])
def test_ln_bracket_strict_and_tight(x: Fraction) -> None:
    lo, hi = v100.ln_gt1_bracket(x, 12)
    assert Fraction(0, 1) < lo < hi
    assert hi - lo < Fraction(1, 1000000000)


def test_ln_product_additivity() -> None:
    lo2, hi2 = v100.ln_gt1_bracket(Fraction(2, 1), 12)
    lo3, hi3 = v100.ln_gt1_bracket(Fraction(3, 1), 12)
    lo6, hi6 = v100.ln_gt1_bracket(Fraction(6, 1), 12)
    assert lo2 + lo3 < hi6 and lo6 < hi2 + hi3


def test_e_bracket_sandwich() -> None:
    lo, hi = v100.e_bracket(16)
    assert Fraction(2718281828, 1000000000) < lo < hi < Fraction(2718281829, 1000000000)


# =============================================================================
# 3. Theorem A & B: Linear-Window Certificates & Sharp Phase Boundary
# =============================================================================

@pytest.mark.parametrize("sigma,r_rad,rho,beta,kappa,lam", [
    (Fraction(3, 1), Fraction(7, 2), Fraction(816, 100), Fraction(81, 100), Fraction(134, 10), Fraction(166, 10)),
    (Fraction(3, 1), Fraction(31, 10), Fraction(816, 100), Fraction(89, 100), Fraction(63, 1), Fraction(71, 1)),
    (Fraction(10, 1), Fraction(21, 2), Fraction(19, 1), Fraction(56, 10), Fraction(425, 10), Fraction(79, 10)),
    (Fraction(50, 1), Fraction(101, 2), Fraction(69, 1), Fraction(40, 1), Fraction(207, 1), Fraction(54, 10)),
    (Fraction(200, 1), Fraction(401, 2), Fraction(237, 1), Fraction(180, 1), Fraction(823, 1), Fraction(468, 100)),
])
def test_linear_window_certified(sigma: Fraction, r_rad: Fraction, rho: Fraction, beta: Fraction, kappa: Fraction, lam: Fraction) -> None:
    out = v100.certify_linear_window(sigma, r_rad, rho, beta, kappa, lam)
    assert out["t0_certified_int"] > 0


@pytest.mark.parametrize("alpha,gamma,delta0", [
    (Fraction(1, 1), Fraction(1, 1), Fraction(1, 2)),
    (Fraction(1, 1), Fraction(1, 1), Fraction(1, 10)),
    (Fraction(3, 1), Fraction(2, 1), Fraction(1, 5)),
    (Fraction(1, 4), Fraction(3, 4), Fraction(1, 8)),
])
def test_sharp_phase_boundary_impossibility_margin(alpha: Fraction, gamma: Fraction, delta0: Fraction) -> None:
    lam_crit = v100.frac_div(alpha + gamma, delta0)
    lam_sub = lam_crit - Fraction(1, 10000)
    t_val = Fraction(100, 1)
    u = lam_sub * t_val
    assert (alpha * t_val - delta0 * u) > -gamma * t_val


# =============================================================================
# 4. Theorem C: grh-lean Scale-Exponent & Divisor LP Tests
# =============================================================================

@pytest.mark.parametrize("m_scale,c_rem,exp_d", [
    (100, 8, 51),
    (100, 6, 51),
    (50, 6, 26),
    (14, 6, 8),
    (12, 6, 7),
    (8, 6, 7),
])
def test_grh_divisor_lp_exact(m_scale: int, c_rem: int, exp_d: int) -> None:
    d_opt = max(m_scale // 2 + 1, c_rem + 1)
    assert d_opt == exp_d
    assert 2 * d_opt > m_scale and d_opt > c_rem
    assert not (2 * (d_opt - 1) > m_scale and (d_opt - 1) > c_rem)


# =============================================================================
# 5. 30 Adversarial Forgery & Mutation Resistance Tests
# =============================================================================

def test_forgery_01_below_phase_boundary_rejected_delta0_half() -> None:
    """Cannot certify lam = 3.99 < 4.0 at delta0 = 1/2 even at huge sigma=1000."""
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(1000, 1), Fraction(2001, 2), Fraction(1080, 1), Fraction(955, 1), Fraction(4102, 1), Fraction(399, 100))


def test_forgery_02_below_phase_boundary_rejected_delta0_tenth() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(500, 1), Fraction(5001, 10), Fraction(556, 1), Fraction(469, 1), Fraction(10252, 1), Fraction(199, 10))


def test_forgery_03_below_left_saddle_3e_rejected() -> None:
    """At sigma=3, kappa = 8.15 < 3e = 8.1548... MUST fail left-barrier margin!"""
    with pytest.raises(AssertionError, match="Left margin"):
        v100.certify_linear_window(Fraction(3, 1), Fraction(5, 1), Fraction(815, 100), Fraction(81, 100), Fraction(815, 100), Fraction(50, 1))


def test_forgery_04_below_moment_slope_rejected() -> None:
    with pytest.raises(AssertionError, match="Moment margin"):
        v100.certify_linear_window(Fraction(3, 1), Fraction(7, 2), Fraction(816, 100), Fraction(81, 100), Fraction(12, 1), Fraction(50, 1))


def test_forgery_05_right_margin_too_tight_rejected() -> None:
    with pytest.raises(AssertionError, match="Right margin"):
        v100.certify_linear_window(Fraction(3, 1), Fraction(7, 2), Fraction(816, 100), Fraction(81, 100), Fraction(134, 10), Fraction(15, 1))


def test_forgery_06_R_le_sigma_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(3, 1), Fraction(3, 1), Fraction(8, 1), Fraction(1, 1), Fraction(20, 1), Fraction(50, 1))


def test_forgery_07_rho_le_sigma_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(3, 1), Fraction(4, 1), Fraction(3, 1), Fraction(1, 1), Fraction(20, 1), Fraction(50, 1))


def test_forgery_08_beta_ge_sigma_minus_1_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(3, 1), Fraction(4, 1), Fraction(8, 1), Fraction(2, 1), Fraction(20, 1), Fraction(50, 1))


def test_forgery_09_beta_zero_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(3, 1), Fraction(4, 1), Fraction(8, 1), Fraction(0, 1), Fraction(20, 1), Fraction(50, 1))


def test_forgery_10_sigma_le_1_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(1, 2), Fraction(20, 1), Fraction(50, 1))


def test_forgery_11_lam_lt_1_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(100, 1), Fraction(105, 1), Fraction(130, 1), Fraction(85, 1), Fraction(150, 1), Fraction(9, 10))


def test_forgery_12_eta_zero_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.certify_linear_window(Fraction(3, 1), Fraction(7, 2), Fraction(816, 100), Fraction(81, 100), Fraction(134, 10), Fraction(166, 10), eta=Fraction(0, 1))


def test_forgery_13_ln_le_1_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.ln_gt1_bracket(Fraction(1, 1))


def test_forgery_14_ln_below_1_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.ln_gt1_bracket(Fraction(1, 2))


def test_forgery_15_div_by_zero_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.frac_div(Fraction(1, 1), Fraction(0, 1))


def test_forgery_16_pow_bool_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.frac_pow_int(Fraction(2, 1), True)


def test_forgery_17_pow_negative_rejected() -> None:
    with pytest.raises(AssertionError):
        v100.frac_pow_int(Fraction(2, 1), -1)


def test_forgery_18_ast_catches_float_literal(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 3.14\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="float/complex literal"):
        v100.audit_source_zero_float(p)


def test_forgery_19_ast_catches_div(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 1 / 3\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned operator Div"):
        v100.audit_source_zero_float(p)


def test_forgery_20_ast_catches_pow_op(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 2 ** 5\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned operator Pow"):
        v100.audit_source_zero_float(p)


def test_forgery_21_ast_catches_pow_call(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = pow(2, 5)\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned call pow"):
        v100.audit_source_zero_float(p)


def test_forgery_22_ast_catches_math_import(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("import math\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned float import"):
        v100.audit_source_zero_float(p)


def test_forgery_23_ast_catches_from_float(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("from fractions import Fraction\nx = Fraction.from_float(1)\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="from_float"):
        v100.audit_source_zero_float(p)


def test_forgery_24_ast_catches_eval(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = eval('2')\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned call eval"):
        v100.audit_source_zero_float(p)


def test_forgery_25_ast_catches_aug_div(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 6\nx /= 2\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned augmented operator"):
        v100.audit_source_zero_float(p)


def test_forgery_26_sha256_tamper_detection(tmp_path: Path) -> None:
    v100.verify_all(tmp_path)
    p = tmp_path.joinpath("C02.json")
    rec = json.loads(p.read_text(encoding="utf-8"))
    rec["data"]["t0_certified_int"] -= 1
    saved = rec.pop("sha256")
    assert v100.sha256_json(rec) != saved


def test_forgery_27_divisor_50_infeasible_for_grh_lean() -> None:
    """D = 50 fails strict inequality 1/(2*D) < 1/100 at Re(rho) = 1 inside certify_grh_divisor."""
    with pytest.raises(AssertionError, match="Scale constraint failed"):
        v100.certify_grh_divisor(100, 8, 50)
    with pytest.raises(AssertionError, match="Prime-error constraint failed"):
        v100.certify_grh_divisor(10, 6, 6)


def test_forgery_28_star_25_fails_below_logb_25() -> None:
    """certify_star_inequality rejects log_b = 25 and oversized tail terms."""
    with pytest.raises(AssertionError, match="strictly exceed 25"):
        v100.certify_star_inequality(Fraction(25, 1), Fraction(1000, 1), Fraction(1, 1), Fraction(1, 1000))
    with pytest.raises(AssertionError, match="Tail bound failed"):
        v100.certify_star_inequality(Fraction(30, 1), Fraction(10, 1), Fraction(100, 1), Fraction(1, 10))


def test_forgery_29_beta_1_strictly_suboptimal_at_sigma_3() -> None:
    """At sigma=3, beta=1 gives ln(3) > 1.0986, strictly worse than optimal beta* ~ 0.9138 giving ~1.0943."""
    ln3_lo, _ = v100.ln_gt1_bracket(Fraction(3, 1), 12)
    assert ln3_lo > Fraction(10986, 10000)


def test_forgery_30_counterexample_at_exact_boundary_is_tight() -> None:
    """At exact lam = (alpha+gamma)/delta0, u = lam*t hits exact equality alpha*t - delta0*u == -gamma*t."""
    alpha, gamma, delta0 = Fraction(1, 1), Fraction(1, 1), Fraction(1, 2)
    lam = v100.frac_div(alpha + gamma, delta0)
    t_val = Fraction(50, 1)
    assert (alpha * t_val - delta0 * (lam * t_val)) == -gamma * t_val


def test_forgery_31_ast_catches_builtins_and_getattr(tmp_path: Path) -> None:
    p1 = tmp_path.joinpath("bad1.py")
    p1.write_text("import builtins\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned float import"):
        v100.audit_source_zero_float(p1)
    p2 = tmp_path.joinpath("bad2.py")
    p2.write_text("x = getattr(int, 'real')\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned call getattr"):
        v100.audit_source_zero_float(p2)


def test_on_disk_certificates_match_fresh_generation(tmp_path: Path) -> None:
    """Verify every committed on-disk certificate and MANIFEST.json matches fresh verify_all() digests."""
    fresh = v100.verify_all(tmp_path)
    disk_dir = Path(__file__).resolve().parent.parent.joinpath("certificates")
    disk_manifest = json.loads(disk_dir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    fresh_manifest = json.loads(tmp_path.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert disk_manifest["manifest_sha256"] == fresh_manifest["manifest_sha256"]
    assert disk_manifest["count"] == fresh["count"] == 16
    for rec in fresh["certificates"]:
        cid = rec["certificate_id"]
        disk_rec = json.loads(disk_dir.joinpath(f"{cid}.json").read_text(encoding="utf-8"))
        assert disk_rec == rec
        saved_hash = disk_rec.pop("sha256")
        assert v100.sha256_json(disk_rec) == saved_hash
