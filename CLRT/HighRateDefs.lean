module

public import CLRT.RateClasses

/-! Inputs for the upper and lower invariant rates in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.High
open Rates FirstOrder

/-- The constant directional weight in `eq:fisher`, applied to an invariant rule. -/
def Fisher (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
    ∀ C ψ, feasible C n hα ψ → invariant ψ →
    ∀ (a b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 → a^2 ≤ b^2 → b ≠ 0 →
      b^4 * gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ K * Real.exp (-γ*a^2)

/-- A single binary rule with global improvement and the lower bound
of `eq:reserve` on the cone of aperture three. -/
def Reserve (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∃ ψ : Test Data, ψ.Binary ∧ CondSimilar α (asTest ψ (n+2)) ∧
    (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
      meanPower (knownRule n hα) a b u < meanPower ψ a b u) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 3*b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        c * a^2 * Real.exp (-(a^2)/2) * Real.cosh (a * zStar hα) / (1+b)^4 ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u

end CLRT.High
