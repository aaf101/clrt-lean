module
public import CLRT.WideTaylor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Sector geometry for the complex second squared semiaxis (`eq:calibration-large`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Wide
open Scale
variable {x r K A d t : ℝ} {w z : ℂ}

def domain (R : ℝ) := {X : ℂ | R < ‖X‖ ∧ ‖X‖/3 < X.re}

theorem domain_open (R : ℝ) : IsOpen (domain R) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_norm.div_const _) Complex.continuous_re)

/-- The slightly larger sector used in Appendix C.2 lies in this open domain. -/
theorem in_sector {R : ℝ} (hR : 0 < R) {X : ℂ} (hX : R < ‖X‖)
    (ha : |X.arg| ≤ 3*Real.pi/8) : X ∈ domain R := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
  rw [Real.cos_abs,show 3*Real.pi/8 = (Real.pi-Real.pi/4)/2 by ring,
    Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.cos_pi_sub,Real.cos_pi_div_four] at h
  have hp : (1:ℝ)/3 < Real.cos X.arg := by
    apply lt_of_lt_of_le _ h
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hX,?_⟩
  rw [← Complex.norm_mul_cos_arg X]
  linarith only [mul_lt_mul_of_pos_left hp (hR.trans hX)]

open scoped ComplexOrder in
theorem normalize {X : ℂ} (hp : 0 < ‖X‖) (ha : ‖X‖/3 < X.re) :
    ∃ (A : ℝ) (w : ℂ), 0 < A ∧ A^2 = 3*‖X‖ ∧ ‖w‖ < 31/32 ∧
      X = (A:ℂ)^2 * (1-w) ∧ Complex.sqrt X = A * Complex.sqrt (1-w) := by
  let d := 3*‖X‖
  have hd : 0 < d := by unfold d; positivity
  let z := X / (d:ℂ)
  have hz : ‖z‖ = 1/3 := by
    rw [show z = X / (d:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le]
    unfold d; field_simp
  have he : (1:ℝ)/9 < z.re := by
    rw [show z = X / (d:ℂ) from rfl,Complex.div_ofReal_re,lt_div_iff₀ hd]
    unfold d; linarith
  have hw : ‖1-z‖ < 31/32 := by
    have hs := Complex.sq_norm (1-z)
    rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,hz,
      one_mul,Complex.conj_re] at hs
    nlinarith
  refine ⟨Real.sqrt d,1-z,Real.sqrt_pos.mpr hd,Real.sq_sqrt hd.le,hw,?_⟩
  have hx : X = (d:ℂ)*z := (mul_div_cancel₀ X (Complex.ofReal_ne_zero.mpr hd.ne')).symm
  rw [← Complex.ofReal_pow,Real.sq_sqrt hd.le,sub_sub_cancel]
  refine ⟨hx,?_⟩
  conv_lhs => rw [hx,Complex.sqrt,Complex.ofReal_mul_cpow hd.le]
  have hs : Complex.sqrt d = (Real.sqrt d:ℂ) := by
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast hd.le),Complex.ofReal_re]
  exact congrArg (· * Complex.sqrt z) hs

def M (n : ℕ) (X z : ℂ) := ellipsoid n (z, Complex.sqrt X)

theorem analytic (n : ℕ) {X : ℂ} (hX : 0 < X.re) (z : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => M n p.1 p.2) (X,z) := by
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane X
    (Complex.mem_slitPlane_iff.mpr (.inl hX))
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sqrt p.1) (X,z) :=
    hs.comp_of_eq analyticAt_fst rfl
  exact (ellipsoid_analytic n _).comp_of_eq (analyticAt_snd.prod ht) rfl
end CLRT.Wide
