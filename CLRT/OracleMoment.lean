module

public import CLRT.Decision
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# First moment of a competing test

For the first step in the proof of `cor:rate`, keep the mean of T and
the first-stage direction fixed. The score is X = u'S. Under the null,
the derivative of power at zero is the first moment weighted by rejection.
A two-sided minimum at zero therefore forces that moment to vanish.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric Topology

namespace CLRT.Oracle

private theorem score_bound {a r : ℝ} (ha : |a| ≤ 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) :
    ‖r * (Real.exp (a * x - a ^ 2 / 2) * (x - a))‖ ≤
      Real.exp (2 * x) + Real.exp (-2 * x) := by
  have h₁ : a * x - a ^ 2 / 2 ≤ |x| := by
    apply (sub_le_self _ (by positivity)).trans
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h₂ : |x - a| ≤ Real.exp |x| :=
    (abs_sub x a).trans ((add_le_add_right ha _).trans (Real.add_one_le_exp _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (by positivity) hr.2).trans
  apply (mul_le_mul (Real.exp_le_exp.mpr h₁) h₂ (abs_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← two_mul]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem score_deriv (r x a : ℝ) :
    HasDerivAt (fun t : ℝ => r * Real.exp (t * x - t ^ 2 / 2))
      (r * (Real.exp (a * x - a ^ 2 / 2) * (x - a))) a := by
  have h := hasDerivAt_id' a
  have hd := (((h.mul_const x).sub ((h.mul h).div_const 2)).exp).const_mul r
  convert hd using 1
  · simp only [sq, Pi.mul_apply, Pi.sub_apply]
  · simp only [sq, Pi.mul_apply, Pi.sub_apply]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Differentiating the power in the proof of `cor:rate`.
The integrable bound only uses the exponential moments at ±2. -/
theorem power_deriv_at_zero (X : Ω → ℝ) (hx : Measurable X)
    (he : ∀ a : ℝ, Integrable (fun x => Real.exp (a * X x)) P) (ψ : Test Ω) :
    Integrable (fun x => ψ.reject x * X x) P ∧
    HasDerivAt (fun a : ℝ => ∫ x, ψ.reject x * Real.exp (a * X x - a ^ 2 / 2) ∂P)
      (∫ x, ψ.reject x * X x ∂P) 0 := by
  let F := fun (a : ℝ) (x : Ω) => ψ.reject x * Real.exp (a * X x - a ^ 2 / 2)
  let G := fun (a : ℝ) (x : Ω) =>
    ψ.reject x * (Real.exp (a * X x - a ^ 2 / 2) * (X x - a))
  have hψ := ψ.measurable
  have hm (a : ℝ) : Measurable (F a) := by unfold F; fun_prop
  have hg : Measurable (G 0) := by unfold G; fun_prop
  have hi : Integrable (F 0) P := by simpa [F] using ψ.integrable P
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun a => (hm a).aestronglyMeasurable)
    hi hg.aestronglyMeasurable
    (ae_of_all _ (fun x a ha => score_bound
      (show |a| ≤ 1 from le_of_lt (by simpa [mem_ball, Real.dist_eq] using ha))
      (ψ.bounds x) (X x)))
    ((he 2).add (he (-2)))
    (ae_of_all _ fun x a _ => score_deriv (ψ.reject x) (X x) a)
  simpa [F, G] using hd

/-- A two-sided minimum of power at zero implies the score orthogonality
in the proof of `cor:rate`, for any measurable randomized test. -/
theorem moment_zero (X : Ω → ℝ) (hx : Measurable X)
    (he : ∀ a : ℝ, Integrable (fun x => Real.exp (a * X x)) P) (ψ : Test Ω)
    (hl : ∀ a : ℝ, (∫ x, ψ.reject x ∂P) ≤
      ∫ x, ψ.reject x * Real.exp (a * X x - a ^ 2 / 2) ∂P) :
    (∫ x, ψ.reject x * X x ∂P) = 0 := by
  have hm : IsLocalMin (fun a : ℝ =>
      ∫ x, ψ.reject x * Real.exp (a * X x - a ^ 2 / 2) ∂P) 0 := by
    exact Eventually.of_forall fun a => by simpa using hl a
  exact hm.hasDerivAt_eq_zero (power_deriv_at_zero X hx he ψ).2

end CLRT.Oracle

end
