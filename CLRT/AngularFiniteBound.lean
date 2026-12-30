module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite part at the angular endpoint

Subtracting the value at zero keeps the remaining integral absolutely
convergent for real part greater than −1. The omitted constant is
incorporated by its explicit primitive.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.Kummer

/-- `lem:angular`. Finite part of the integral of x^(s−1) f(x) at zero. -/
def finitePart (s : ℂ) (v : ℝ) (f : ℝ → ℂ) :=
  (∫ x in (0:ℝ)..v, (x:ℂ)^(s-1) * (f x - f 0)) + (v:ℂ)^s * f 0 / s

variable {s : ℂ} {v L : ℝ} {f : ℝ → ℂ}

private theorem norm_integrand (s : ℂ) (hb : ∀ x ∈ Icc 0 v, ‖f x - f 0‖ ≤ L*x)
    {x : ℝ} (hx : x ∈ Ioc 0 v) :
    ‖(x:ℂ)^(s-1) * (f x - f 0)‖ ≤ L*x^s.re := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re,
    Real.rpow_sub_one hx.1.ne']
  exact (mul_le_mul_of_nonneg_left (hb x (Ioc_subset_Icc_self hx))
    (div_nonneg (Real.rpow_nonneg hx.1.le _) hx.1.le)).trans_eq
      (by rw [mul_left_comm,div_mul_cancel₀ _ hx.1.ne'])

/-- `lem:angular`. A linear rate of vanishing after subtraction gives
absolute integrability of the remainder. -/
theorem finitePart_integrable (hs : -1 < s.re) (hv : 0 < v)
    (hf : ContinuousOn f (Icc 0 v)) (hb : ∀ x ∈ Icc 0 v, ‖f x - f 0‖ ≤ L*x) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s-1) * (f x - f 0)) volume 0 v := by
  apply ((intervalIntegral.intervalIntegrable_rpow' hs).const_mul L).mono_fun'
  · rw [uIoc_of_le hv.le]
    have hc : ContinuousOn (fun x : ℝ => (x:ℂ)^(s-1)) (Ioc 0 v) :=
      Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
        (fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx.1)
    exact (hc.mul ((hf.mono Ioc_subset_Icc_self).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hv.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_integrand s hb hx

/-- `lem:angular`. Explicit bound on the finite part, including the
term at the upper endpoint and the pole at s = 0. -/
theorem finitePart_bound (hs : -1 < s.re) (h₀ : s ≠ 0) (hv : 0 < v)
    (hf : ContinuousOn f (Icc 0 v)) (hb : ∀ x ∈ Icc 0 v, ‖f x - f 0‖ ≤ L*x) :
    ‖finitePart s v f‖ ≤ L*v^(s.re+1)/(s.re+1) + v^s.re * ‖f 0‖ / ‖s‖ := by
  have hi := finitePart_integrable hs hv hf hb
  have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v) hs).const_mul L
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (intervalIntegral.norm_integral_le_integral_norm hv.le).trans
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hv.le hi.norm hr
      (fun x hx => norm_integrand s hb (Ioo_subset_Ioc_self hx))).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hs),
      Real.zero_rpow (by linarith only [hs] : s.re+1 ≠ 0),sub_zero,← mul_div_assoc]
  · rw [le_div_iff₀ (norm_pos_iff.mpr h₀),← norm_mul,div_mul_cancel₀ _ h₀,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hv]

/-- `lem:angular`. On the usual integrable half-plane the finite part
agrees with the ordinary integral. -/
theorem finitePart_eq_integral (hs : 0 < s.re) (hv : 0 < v)
    (hf : ContinuousOn f (Icc 0 v)) :
    finitePart s v f = ∫ x in (0:ℝ)..v, (x:ℂ)^(s-1) * f x := by
  have h₀ : s ≠ 0 := by intro h; simp [h] at hs
  have h : -1 < (s-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hi := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) h
  have hf' := hi.mul_continuousOn (f := _) (g := f) (by rwa [uIcc_of_le hv.le])
  unfold finitePart
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hf' (hi.mul_const _),intervalIntegral.integral_mul_const,
    integral_cpow (Or.inl h), sub_add_cancel,Complex.ofReal_zero,Complex.zero_cpow h₀,
    sub_zero,div_mul_eq_mul_div,sub_add_cancel]

/-- `lem:angular`. A factor of x eliminates the finite-part
correction altogether. -/
theorem finitePart_mul (s : ℂ) (h₀ : s ≠ 0) (hv : 0 < v) (f : ℝ → ℂ) :
    finitePart s v (fun x => (x:ℂ)*f x) = ∫ x in (0:ℝ)..v, (x:ℂ)^s * f x := by
  simp only [finitePart, Complex.ofReal_zero, zero_mul, sub_zero, mul_zero, zero_div, add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hv.le]
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · simp [← h, Complex.zero_cpow h₀]
  · have hn := Complex.ofReal_ne_zero.mpr h.ne'
    dsimp only
    rw [← mul_assoc,Complex.cpow_sub _ _ hn,Complex.cpow_one,div_mul_cancel₀ _ hn]

end CLRT.Kummer
