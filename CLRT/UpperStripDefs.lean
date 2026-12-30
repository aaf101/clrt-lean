module

public import CLRT.RateClasses

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Upper
open FirstOrder

variable {α : ℝ}

/-- `sec:logproof`. Only the added rejection mass on the CLRT
acceptance region is needed for this bound. -/
def positive (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) := max (ψ.reject p - (clrtLevel n hα).1.reject p) 0

/-- `sec:logproof`. Signed distance in the projection statistic to
the CLRT cutoff. The untruncated cutoff suffices on acceptance. -/
def offset (n : ℕ) (α : ℝ) (p : Columns (n+2)) :=
  let q := colSq p.2
  let y := colDot p.1 p.2 ^ 2 / q
  Rates.boundary (knownCritical n α) q (colSq p.1 - y) - y

/-- `sec:logproof`. Exponentially weighted added rejection. -/
def weighted (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (γ : ℝ) (p : Columns (n+2)) := positive n hα ψ p * Real.exp (γ * colSq p.2 / 2)

/-- `sec:logproof`. Weighted loss with the additional boundary factor. -/
def loss (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (l : ℝ) (p : Columns (n+2)) :=
  positive n hα ψ p * |offset n α p| * Real.exp (l * colSq p.2 / 2)

/-- `sec:logproof`. The uniform moment bound on the loss. -/
def LossBound (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ l ∈ Ioo (1:ℝ) 2, ∃ B : ℝ, 0 < B ∧ ∀ ψ, Rates.feasible C n hα ψ →
    Integrable (loss n hα ψ l) (columnsLaw 0 0) ∧
    (∫ p, loss n hα ψ l p ∂columnsLaw 0 0) ≤ B

/-- `sec:logproof`. The corresponding uniform moment bound on the
positive part of the change in rejection. -/
def WeightedBound (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ γ ∈ Ioo (1:ℝ) (3/2), ∃ B : ℝ, 0 < B ∧ ∀ ψ, Rates.feasible C n hα ψ →
    Integrable (weighted n hα ψ γ) (columnsLaw 0 0) ∧
    (∫ p, weighted n hα ψ γ p ∂columnsLaw 0 0) ≤ B

end CLRT.Upper
