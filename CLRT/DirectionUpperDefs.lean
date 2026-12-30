module

public import CLRT.RateClasses

/-! Direction-weighted version of `eq:fisher` on the unit sphere. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.DirectionUpper
open Rates FirstOrder

/-- For data-independent weights the local slope L is measured in
unit-sphere coordinates. The radius factor then has power four. -/
def Weighted (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C ψ, feasible C n hα ψ → ∀ a b : ℝ, a^2 ≤ b^2 → b ≠ 0 →
    ∀ f L : (Fin (n+2) → ℝ) → ℝ, Measurable f → Measurable L →
      (∃ B : ℝ, ∀ u, colSq u = 1 → f u ∈ Icc 0 B ∧ L u ∈ Icc 0 B) →
      (∀ u v, colSq u = 1 → colSq v = 1 →
        |f u - f v| ≤ Real.sqrt (colSq (u-v)) * (L u + L v)) →
      b^4 * (∫ u, (f u)^2 * gain (columnsLaw (a • u) (b • u)) ψ
        (clrtLevel n hα).1 ∂directions (n+2)) ≤
      K * ((∫ u, (f u)^2 ∂directions (n+2)) + (∫ u, (L u)^2 ∂directions (n+2)))

end CLRT.DirectionUpper
