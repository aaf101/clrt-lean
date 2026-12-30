module

public import CLRT.Main
public import CLRT.InversionCircular

@[expose] public section
noncomputable section

open Set
namespace CLRT.Inversion

/-- `cor:inversion` in standardized coordinates. One binary test is inverted
for all coefficient values, sampling parameters and angular directions.
This uses `thm:main` at the original level and agreement cutoff. -/
theorem corollary_two (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      (∀ (C : Coordinates) (β : ℝ) (w : Fin (n+2) → ℝ),
        CoefficientConclusions (n+2) α (knownRule n hα) ψ C β w) ∧
      CircularConclusions (n+2) α δ (knownRule n hα) ψ := by
  obtain ⟨ψ,δ,h,_⟩ := known_improvement n hα ξ hξ
  exact ⟨ψ,δ,h,confidence_sets n hα h⟩

end CLRT.Inversion
