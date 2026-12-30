module

public import CLRT.SwapFixed
public import CLRT.SwapSimultaneous
public import CLRT.SwapLimit

/-!
# The common witness in Theorem 2

The lower inequalities also hold at the threshold. The upper rates
are separate claims about all feasible tests.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.Swap
open Rates FirstOrder

/-- `thm:log`, lower halves of `eq:uniformsharp` and the null
disagreement assertion. A single binary test satisfies both bounds.
Its exact conditional size and all-parameter improvement hold even at
radii below the respective asymptotic thresholds. -/
theorem common_lower (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α ≤ alphaZero) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      (∀ C, Rates.feasible C n hα (asTest ψ (n+2))) ∧ invariant (asTest ψ (n+2)) ∧
      (∀ S T, (asTest ψ (n+2)).reject (-S,T) = (asTest ψ (n+2)).reject (S,T) ∧
              (asTest ψ (n+2)).reject (S,-T) = (asTest ψ (n+2)).reject (S,T)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1) ∧
      NullLower n hα ψ := by
  obtain ⟨ψ,δ,hi,hg,hd⟩ := simultaneous n hα ht (fixed_exchange n hα ht)
  exact ⟨ψ,δ,hi,fun C => (hi.dominates 0 C (known_clrt_condSimilar n hα)).1,
    invariant_data ψ,separate_signs ψ,hg,hd⟩


/-- `eq:logpower`. The lower bound on D holds uniformly over structural
coordinates and includes α equal to twice the left tail at minus one. -/
theorem disagreement_lower (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α ≤ alphaZero) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C,
      Real.exp (-(1/6+ε)*R^2) ≤ D C n hα R := by
  obtain ⟨ψ,_,_,hf,_,_,_,hd⟩ := common_lower n hα ht
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  intro ε hε
  filter_upwards [hd ε hε] with R hR
  intro C
  have h := le_D (hf C) (a := 0) (b := R) (R := R) (by simp) hu
  rw [zero_smul] at h
  exact (hR u hu).trans h

end CLRT.Swap

