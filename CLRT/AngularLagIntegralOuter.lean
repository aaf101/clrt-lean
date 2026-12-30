module

public import CLRT.VolterraTriangleWeighted
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the outer weighted integral of `lem:flat`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Volterra

/-- The outer Laplace and power weights in the cancellation identity. -/
def outer (ω : ℂ) (q d : ℝ) (f : ℝ → ℂ) :=
  ∫ ξ in (0:ℝ)..d, (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) * f ξ

variable {ω : ℂ} {q d a E : ℝ} {h : ℝ → ℂ}

theorem outer_integrable (q : ℝ) (hd : 0 ≤ d) (hω : 0 < ω.re)
    (hh : ContinuousOn h (Icc 0 d)) :
    IntervalIntegrable (fun ξ : ℝ => (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) * h ξ)
      volume 0 d := by
  have hi : IntervalIntegrable (fun ξ : ℝ => (ξ:ℂ)^(ω-1)) volume 0 d := by
    apply intervalIntegral.intervalIntegrable_cpow'
    rw [Complex.sub_re,Complex.one_re]
    linarith
  have he : Continuous (fun ξ : ℝ => (Real.exp (-q*ξ/2):ℂ)) := by fun_prop
  exact (hi.continuousOn_mul he.continuousOn).mul_continuousOn (by rwa [uIcc_of_le hd])

/-- The integral of the power weight costs at most 1/a, uniformly over
the admissible exponents and endpoints. -/
theorem outer_bound (hd : d ∈ Ioc (0:ℝ) 1) (ha : 0 < a) (hω : a ≤ ω.re)
    (hE : 0 ≤ E) (hb : ∀ ξ ∈ Icc (0:ℝ) d, Real.exp (-q*ξ/2) * ‖h ξ‖ ≤ E) :
    ‖outer ω q d h‖ ≤ E/a := by
  have hp := ha.trans_le hω
  have h₀ : -1 < ω.re-1 := by linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d) h₀
  refine (intervalIntegral.norm_integral_le_of_norm_le hd.1.le
    (ae_of_all _ fun ξ hξ => ?_) (hi.const_mul E)).trans ?_
  · rw [norm_mul,norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hξ.1,Complex.sub_re,Complex.one_re,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (Ioc_subset_Icc_self hξ))
      (Real.rpow_nonneg hξ.1.le _)
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl h₀),sub_add_cancel,
      Real.zero_rpow hp.ne',sub_zero,← mul_div_assoc]
    exact div_le_div₀ hE (mul_le_of_le_one_right hE (Real.rpow_le_one hd.1.le hd.2 hp.le))
      ha hω

end CLRT.Volterra
