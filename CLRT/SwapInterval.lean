module

public import CLRT.SwapIntervalMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of the leading likelihood term in the exchange

Appendix `sec:logproof` moves probability d across the boundary.
The constant part of the likelihood cancels by equal null mass.
Only the variation on the two adjacent strips contributes to the loss.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Swap

variable {c C K Y d : ℝ}

/-- Appendix `sec:logproof`. The change is integrable for every width. -/
theorem delta_integrable (Y d : ℝ) : Integrable (delta Y d) (chiSqLaw 1) :=
  ((integrable_const (1:ℝ)).indicator (left_measurable Y d)).sub
    ((integrable_const (1:ℝ)).indicator (right_measurable Y d))

/-- Appendix `sec:logproof`. The exchange does not change null mass. -/
theorem Strips.balance (h : Strips c C K Y d) : (∫ y, delta Y d y ∂chiSqLaw 1) = 0 := by
  unfold delta
  have hi : Integrable (1 : ℝ → ℝ) (chiSqLaw 1) := integrable_const _
  rw [integral_sub (hi.indicator (left_measurable Y d)) (hi.indicator (right_measurable Y d)),
    integral_indicator_one (left_measurable Y d),integral_indicator_one (right_measurable Y d),
    h.left_mass,h.right_mass,sub_self]

/-- Appendix `sec:logproof`. The combined probability of changed
decisions is twice the width of either strip. -/
theorem Strips.disagreement (h : Strips c C K Y d) :
    (∫ y, |delta Y d y| ∂chiSqLaw 1) = 2*d := by
  have ht (y : ℝ) : |delta Y d y| =
      (leftStrip Y d).indicator 1 y + (rightStrip Y d).indicator 1 y := by
    by_cases hl : y ∈ leftStrip Y d
    · have hr := Set.disjoint_left.mp (strips_disjoint Y d) hl
      simp [delta,hl,hr]
    by_cases hr : y ∈ rightStrip Y d <;> simp [delta,hl,hr]
  have hi : Integrable (1 : ℝ → ℝ) (chiSqLaw 1) := integrable_const _
  simp_rw [ht]
  rw [integral_add (hi.indicator (left_measurable Y d)) (hi.indicator (right_measurable Y d)),
    integral_indicator_one (left_measurable Y d),integral_indicator_one (right_measurable Y d),
    h.left_mass,h.right_mass,two_mul]

variable {g : ℝ → ℝ} {L : ℝ}

private theorem centered_bound (h : Strips c C K Y d) (hL : 0 ≤ L)
    (hl : ∀ y ∈ Icc (c/2) (2*C), |g y - g Y| ≤ L*|y-Y|) (y : ℝ) :
    ‖delta Y d y * (g y - g Y)‖ ≤ |delta Y d y| * (L*(K*d)) := by
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hy : delta Y d y = 0
  · simp [hy]
  obtain ⟨hm,hd⟩ := h.support hy
  exact mul_le_mul_of_nonneg_left ((hl y hm).trans
    (mul_le_mul_of_nonneg_left hd hL)) (abs_nonneg _)

private theorem centered_integrable (h : Strips c C K Y d) (hg : Measurable g) (hL : 0 ≤ L)
    (hl : ∀ y ∈ Icc (c/2) (2*C), |g y - g Y| ≤ L*|y-Y|) :
    Integrable (fun y => delta Y d y * (g y - g Y)) (chiSqLaw 1) := by
  have hm : Measurable (delta Y d) :=
    delta_measurable_apply measurable_const measurable_const measurable_id
  exact ((delta_integrable Y d).abs.mul_const (L*(K*d))).mono'
    (hm.mul (hg.sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ (centered_bound h hL hl))

/-- Appendix `sec:logproof`. Only local control of the weight is needed
for its product with the signed change to be integrable. -/
theorem Strips.weighted_integrable (h : Strips c C K Y d) (hg : Measurable g) (hL : 0 ≤ L)
    (hl : ∀ y ∈ Icc (c/2) (2*C), |g y - g Y| ≤ L*|y-Y|) :
    Integrable (fun y => delta Y d y * g y) (chiSqLaw 1) := by
  have hi := (centered_integrable h hg hL hl).add ((delta_integrable Y d).mul_const (g Y))
  exact hi.congr (ae_of_all _ fun y => by rw [Pi.add_apply,mul_sub,sub_add_cancel])

/-- Appendix `sec:logproof`. The exact cancellation of the constant
part leaves a loss of at most twice K times the local slope bound
times the squared strip width. Monotonicity of the weight is unnecessary. -/
theorem Strips.weighted (h : Strips c C K Y d) (hg : Measurable g) (hL : 0 ≤ L)
    (hl : ∀ y ∈ Icc (c/2) (2*C), |g y - g Y| ≤ L*|y-Y|) :
    |∫ y, delta Y d y * g y ∂chiSqLaw 1| ≤ 2*K*L*d^2 := by
  have hb := norm_integral_le_of_norm_le ((delta_integrable Y d).abs.mul_const (L*(K*d)))
    (ae_of_all _ (centered_bound h hL hl))
  simp only [mul_sub] at hb
  rw [integral_sub (h.weighted_integrable hg hL hl) ((delta_integrable Y d).mul_const (g Y)),
    integral_mul_const,h.balance,zero_mul,sub_zero,Real.norm_eq_abs,
    integral_mul_const,h.disagreement] at hb
  exact hb.trans_eq (by ring)

end CLRT.Swap
