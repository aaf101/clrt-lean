module

public import CLRT.Exact
public import CLRT.BoxGeometrySwap
public import CLRT.SpectralProfile
public import CLRT.Pole
public import CLRT.LemmaOneReduction
public import CLRT.Classification
public import CLRT.Small
public import CLRT.Infinity

/-!
# The known-covariance classification in the standardized experiment

The four quantitative statements isolated in LemmaOneReduction are
all proved. In particular the same exponent is used for the spectral
profile and both sides of the pole comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT

/-- Lemma 1, `lem:positive`. The positive lower bound holds for every
eligible tilt, including levels on either side of the rate threshold. -/
theorem lemma_one : LemmaOne := by
  intro n α hα ξ c τ hξ hc he hτ hu
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hu
  have hC : 1 < Real.sqrt (c/τ) := by
    rw [Real.lt_sqrt zero_le_one,one_pow,lt_div_iff₀ hτ]
    linarith
  obtain ⟨M,hM,hs⟩ := Scale.spectral_step hC
  exact dual_of_bounds n hα hξ hc he hτ hu hM (Sector.estimate n)
    (Scale.box_estimates n hα hξ hτ hl) hs
    (Scale.pole_step n hα hc he hτ (by linarith))

/-- The improvement in `thm:main`, including `eq:size` and `eq:gain`.
One binary rule on the three invariant statistics works simultaneously
for all structural parameters. Its symmetries follow from
`separate_signs` and `simultaneous_rotation`. -/
theorem known_improvement (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ C : Coordinates, Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
        (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) :=
  known_given_lemma_one lemma_one n hα ξ hξ

/-- Theorem 1, `thm:main`, in the two-column experiment `eq:experiment`.
Admissibility allows arbitrary measurable randomized competitors. -/
theorem classification (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates) :
    (¬ Admissible (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀)
      (asTest (levelRule hα n) (n+1))) ↔ 2 ≤ n+1 :=
  classification_given_lemma_one lemma_one n hα C

end CLRT
