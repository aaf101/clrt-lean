module

public import CLRT.VolterraIntegralMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear vanishing and the exponential weight

The first row of `eq:volterra` has a fixed value at zero. Its weighted
differences contain a factor t. For the constant part of the kernel
integrate this factor exactly. For the remainder, use the explicit
moment estimate after scaling the first argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Volterra

variable {a₀ a b L x : ℝ} {ω : ℂ}

theorem cpow_integrable (hω : 0 < ω.re) :
    IntervalIntegrable (fun t : ℝ => (t:ℂ)^(ω-1)) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_cpow'
  rw [Complex.sub_re,Complex.one_re]
  linarith

theorem weighted_integrable (hω : 0 < ω.re) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ => (t:ℂ)^(ω-1) * f t) volume 0 1 :=
  (cpow_integrable hω).mul_continuousOn (by rwa [uIcc_of_le zero_le_one])

private theorem cpow_linear {t : ℝ} (ht : 0 < t) :
    ‖(t:ℂ)^(ω-1)‖ * t = t^ω.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re,
    Real.rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne']

/-- `lem:flat`. Linear vanishing, as supplied by Schwarz's lemma,
reduces the integral norm bound to B/(1+Re ω). -/
theorem schwarz_estimate (hω : 0 < ω.re) {B : ℝ} {f : ℝ → ℂ}
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, ‖f t‖ ≤ B * t) :
    ‖∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * f t‖ ≤ B / (1+ω.re) := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by linarith : -1 < ω.re)
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun t ht => ?_) (hi.const_mul B)).trans_eq ?_
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)).trans_eq
      (by rw [mul_left_comm,cpow_linear ht.1])
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1 < ω.re)),
      Real.one_rpow,Real.zero_rpow (by linarith : ω.re+1 ≠ 0),sub_zero,add_comm ω.re,
      ← mul_div_assoc,mul_one]

private theorem weighted_power (ha : 0 < a) (hx : 0 ≤ x) (hL : 0 < L) :
    x * (∫ t in (0:ℝ)..1, t^a * Real.exp (-L*x*(1-t))) ≤ 2/L := by
  have h := scaled_bound (a := a+1) zero_lt_one (by linarith) hx hL
  norm_num at h
  simpa only [neg_mul] using h

private theorem power_mass (ha : 0 < a) :
    (∫ t in (0:ℝ)..1, t^a) = 1/(1+a) := by
  simpa only [add_sub_cancel_left,add_comm a] using rpow_mass (add_pos ha zero_lt_one)

private theorem kernel_majorant {B D N t : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hx : 0 ≤ x) (hL : 0 ≤ L) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖(t:ℂ)^(ω-1)‖ * (t * Real.exp (-L*x*(1-t)) * (B + x*D) * N) ≤
      (B * t^ω.re + D * x * (t^ω.re * Real.exp (-L*x*(1-t)))) * N := by
  have he : Real.exp (-L*x*(1-t)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hL) hx) (sub_nonneg.mpr ht.2))
  rw [← mul_assoc,← mul_assoc,← mul_assoc,cpow_linear ht.1]
  apply mul_le_mul_of_nonneg_right _ hN
  have hi := mul_le_of_le_one_right (mul_nonneg hB (Real.rpow_nonneg ht.1.le ω.re)) he
  linarith only [hi]

/-- `lem:flat`. In the weighted linear norm the Lipschitz constant is
uniform in the interval length. The second term can be made arbitrarily
small by increasing L, with no restriction on the kernel away from zero
beyond the stated linear bound. -/
theorem weighted_schwarz (hω : 0 < ω.re) {B D N : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hx : 0 ≤ x) (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, ‖f t‖ ≤ t * Real.exp (-L*x*(1-t)) * (B + x*D) * N) :
    ‖∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * f t‖ ≤ (B / (1+ω.re) + D*(2/L)) * N := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by linarith : -1 < ω.re)
  have he : Continuous (fun t : ℝ => Real.exp (-L*x*(1-t))) := by fun_prop
  have hg := hi.mul_continuousOn he.continuousOn
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun t ht => ?_) (((hi.const_mul B).add (hg.const_mul (D*x))).mul_const N)).trans ?_
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)).trans
      (kernel_majorant hB hN hx hL.le ht)
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add (hi.const_mul B)
      (hg.const_mul (D*x)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      power_mass hω,mul_one_div,mul_assoc D]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_power hω hx hL) hD)) hN

end CLRT.Volterra
