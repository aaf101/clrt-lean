module

public import CLRT.ABCPhaseDerivative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control of the removable angular singularity in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

variable {q y d v S : ℝ} {l : ℂ}

private theorem exp_gap (hl : 0 ≤ l.re) (hS : ‖l‖ ≤ S) (a b : ℝ) :
    ‖Complex.exp (l*a) - Complex.exp (l*b)‖ ≤
      Real.exp (max (l.re*a) (l.re*b)) * S * |a-b| := by
  have hd (t : ℝ) (_ : t ∈ uIcc b a) :
      HasDerivAt (fun x : ℝ => Complex.exp (l*x)) (Complex.exp (l*t)*l) t := by
    simpa only [mul_one, Complex.ofReal_one] using (((hasDerivAt_id' t).ofReal_comp.const_mul l).cexp)
  have hc : Continuous (fun t : ℝ => Complex.exp (l*t)*l) := by fun_prop
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,
    sub_zero,Complex.ofReal_re]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) hS (norm_nonneg _) (Real.exp_pos _).le
  rw [← mul_max_of_nonneg _ _ hl, max_comm]
  exact mul_le_mul_of_nonneg_left ht.2 hl

theorem J_zero (l : ℂ) (q y d : ℝ) :
    J l q y d 0 = Complex.exp (l*↑(q/2)) := by simp [J]

/-- A sharper estimate when y = 0 preserves the two endpoint
exponents needed for the large residual region in `eq:ABC`. -/
theorem norm_J_sub_zero_axis (hl : 0 ≤ l.re) (hS : ‖l‖ ≤ S) (hq : 0 ≤ q)
    (hd : 0 ≤ d) (hv : 0 ≤ v) :
    ‖J l q 0 d v - J l q 0 d 0‖ ≤
      v/2 * (S*(q+d)) * Real.exp (max (l.re*q/2) (l.re*((1-v)*q+v*d)/2)) := by
  rw [J_zero, J, zero_add, mul_zero, Real.sqrt_zero, Complex.ofReal_zero,
    mul_zero, Complex.cosh_zero, mul_one]
  refine (exp_gap hl hS _ _).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, max_comm, show ((1-v)*q+v*d)/2-q/2 = v/2*(d-q) by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ v/2 by positivity)]
  have hp := (norm_nonneg l).trans hS
  have ha : |d-q| ≤ q+d := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
    (by positivity)).trans_eq ?_
  ring

private theorem moving_y_bound (hl : 0 ≤ l.re) (hS : ‖l‖ ≤ S) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖J l q y d v - J l q 0 d v‖ ≤
      v/2 * (S+q*S^2) * Real.exp (l.re*(q+y+d)/2) * y := by
  rw [J_sub l hq le_rfl hy d hv]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := v/2 * (S+q*S^2) * Real.exp (l.re*(q+y+d)/2)) ?_).trans_eq ?_
  · rw [uIoc_of_le hy]
    intro u hu
    have h₀ := hv.1
    have h₁ := (norm_nonneg l).trans hS
    refine (norm_slope_le hl hS hq hu.1.le hd hv).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hl) (by norm_num)
  · rw [sub_zero,abs_of_nonneg hy]

/-- The difference from the common v=0 term has a factor v.
This is the integrable majorant at the angular endpoint of `eq:ABC`. -/
theorem norm_J_sub_zero_le (hl : 0 ≤ l.re) (hS : ‖l‖ ≤ S) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖J l q y d v - J l q y d 0‖ ≤
      v/2 * ((S+q*S^2)*y + S*(q+d)) * Real.exp (l.re*(q+y+d)/2) := by
  have h₀ := hv.1
  have h₁ := (norm_nonneg l).trans hS
  have ht : max (l.re*q/2) (l.re*((1-v)*q+v*d)/2) ≤ l.re*(q+y+d)/2 := by
    refine max_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith) hl) (by norm_num)) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hl) (by norm_num))
    linarith [mul_nonneg hv.1 hq, mul_nonneg (sub_nonneg.mpr hv.2) hd]
  have h := (norm_J_sub_zero_axis hl hS hq hd hv.1).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by positivity))
  rw [J_zero, ← J_zero l q 0 d, ← sub_add_sub_cancel _ (J l q 0 d v)]
  refine ((norm_add_le _ _).trans (add_le_add (moving_y_bound hl hS hq hy hd hv) h)).trans_eq ?_
  ring

end CLRT.ABC
