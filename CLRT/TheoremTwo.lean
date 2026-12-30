module

public import CLRT.ABCMoments
public import CLRT.UpperReduction

/-! Exact logarithmic rates at conventional significance levels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Upper
open Rates FirstOrder

/-- Theorem 2, `thm:log`, including `eq:logpower` and `eq:uniformsharp`.
One fixed binary rule attains the uniform power lower bound and the
null disagreement rate. The upper bounds cover all measurable randomized
competitors in the comparison class. -/
theorem theorem_two (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) :
    Tendsto (fun R => Real.log (G C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (I C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (A C n hα w R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (D C n hα R) / R^2) atTop (𝓝 (-(1/6))) ∧
    UniformUpper C n hα ∧
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      (∀ C, Rates.feasible C n hα (asTest ψ (n+2))) ∧ invariant (asTest ψ (n+2)) ∧
      (∀ S T, (asTest ψ (n+2)).reject (-S,T) = (asTest ψ (n+2)).reject (S,T) ∧
              (asTest ψ (n+2)).reject (S,-T) = (asTest ψ (n+2)).reject (S,T)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1) ∧
      ∀ u : ℝ → Fin (n+2) → ℝ, (∀ R, colSq (u R) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2)
          atTop (𝓝 (-(1/6))) := by
  obtain ⟨ha,hb⟩ := ABC.moments C n hα ht
  exact theorem_two_of_moments C n hα ht hn hi ha hb

end CLRT.Upper
