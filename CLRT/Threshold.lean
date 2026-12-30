module

public import CLRT.CriticalMoment
public import CLRT.CriticalRapid
public import CLRT.ConventionalFigure

/-!
# The critical level and the full switching comparison

At the endpoint we use the regularized angular identity and its secant.
This is a different derivation from the annular estimates in `sec:rapid`.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.Critical

/-- A consequence of the alternative argument for `thm:rates` (i).
The constant c is strictly positive. No sharp value is asserted. -/
theorem exponential (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ R : ℝ, 0 < R →
      Rates.D C n hα R ≤ M * Real.exp (-c * R^2) :=
  exponential_of_loss (fun _ hf => loss_moment hf ht)

/-- Theorem 3(i), `thm:rates`. The bound is uniform over all feasible
tests, directions and signals, including radius zero. -/
theorem theorem_three_i (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 0 ≤ R → Rates.D C n hα R ≤ B / (1+R)^N :=
  rapid_of_loss (fun _ hf => loss_moment hf ht) N

/-- Proposition 3, `prop:switch`. Both the uniform LM limit and the strict
loss for a test that eventually switches hold through the endpoint. -/
theorem proposition_three (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α ≤ alphaZero) : Conventional.SwitchResult C n hα := by
  rcases ht.eq_or_lt with he|hl
  · exact switch_of_loss (fun _ hf => loss_moment hf he)
  · exact Conventional.switch_below C n hα hl

end CLRT.Critical
