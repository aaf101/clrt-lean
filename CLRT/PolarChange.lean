module

public import CLRT.PolarChangeResidual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

/-- `sec:angular`. Conditional power at the shifted mean. The error is
quadratic in the mass perturbation and retains the dependence on the
angle between the true and estimated first-stage lines. Both bounds
hold for all nonnegative a, with a common constant independent of the
chosen field, its scale and the observed direction. -/
theorem change_bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {B : ℝ} (_hB : 0 < B) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {L ε : ℝ} {f : ℝ → ℝ → ℝ},
      Measurable (Function.uncurry f) → 2 ≤ L → ε ∈ Icc (0:ℝ) η →
      (∀ t ≥ L, ∀ N : Fin (n+2) → ℝ, colSq N = 1 → colSq (field n (f t) N) ≤ B) →
      ChangeEstimate n hα f ε L C := by
  obtain ⟨M,η,h⟩ := change_window n hα B
  let z := zStar hα
  let R := z + 2 * margin M
  let C := max (max (slopeCost z M) (margin M)) (max (M*R^2) R)
  have hc₁ : slopeCost z M ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc₂ : margin M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc₃ : M*R^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₄ : R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hz : 0 < z := (zStar_spec hα).1
  have hc : 0 < C := (margin_pos h.min).trans_le hc₂
  refine ⟨C,η,hc,h.small.1,?_⟩
  intro L ε f hf hL hε hw
  refine ⟨fun hf' => dirRule_similar h hf' hL hε hw,?_,?_⟩
  · intro t ht N u hN hu a ha
    refine (conditional_error h hf hL ht hε ha hN hu (hw t ht N hN)).1.trans ?_
    let W := colSq (field n (f t) N)
    let s := sqrt (1 - colDot N u ^ 2)
    have ht' : 0 < t := by linarith only [hL,ht]
    have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : 0 ≤ s := sqrt_nonneg _
    have hA := sinh_nonneg_iff.mpr (mul_nonneg ha hz.le)
    calc
      errorCost z M a s t * (ε^2 / t^2 * W) ≤
          (C * (a*sinh (a*z)) * exp (C * (a*s + a / t))) * (ε^2 / t^2 * W) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hc₁ (by positivity))
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₂ (by positivity)))
            (exp_pos _).le (by positivity)) (by positivity)
      _ = C * ε^2 / t^2 * W * (a * sinh (a*z)) * exp (C * (a*s + a/t)) := by ring
  · intro t ht N u hN hu a ha
    have he := hε.1
    refine (conditional_error h hf hL ht hε ha hN hu (hw t ht N hN)).2.trans ?_
    calc
      ε*M * crudeCost z M a = (M*R^2) * ε * a^2 * exp (R*a) := by
        unfold crudeCost R
        ring
      _ ≤ C * ε * a^2 * exp (C*a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₃ he) (sq_nonneg _))
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₄ ha)) (exp_pos _).le (by positivity)

end CLRT.Favor

