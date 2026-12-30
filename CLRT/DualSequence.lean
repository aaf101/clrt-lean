module

public import CLRT.Known
public import CLRT.Escape

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT

instance : Nonempty Alt := ⟨⟨1, 0, zero_lt_one, le_rfl⟩⟩

/-- `eq:objective` and `lem:positive` for the actual standardized experiment. -/
def dualRatio (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ξ τ : ℝ) (ρ : FinitePrior Alt) : ℝ :=
  let P := centralData (n+2)
  let φ := (knownRule n hα).reject
  momentObjective P (calibratedTests P coordQ α (agreement ξ) φ)
    φ (kernel_conditions (0 : Fin (n+2))).weights ρ /
    tiltNormalizer (fun i => Real.exp (τ * (i.a ^ 2 + i.b ^ 2) / 2)) ρ

/-- `lem:positive`. This equivalence identifies precisely the sequences
that have to be excluded in Appendices B–E. -/
theorem dual_iff_no_sequence (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ξ τ : ℝ) :
    DualBound n hα ξ τ ↔
    ¬ ∃ ρ : ℕ → FinitePrior Alt, Tendsto (fun j => dualRatio n hα ξ τ (ρ j)) atTop (𝓝 0) :=
  positive_dual_iff_no_vanishing
    (calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ))
    (kernel_conditions (0 : Fin (n+2))).weights Alt.a Alt.b τ

/-- `sec:dual`. Admissibility would imply such a vanishing sequence for
every nonnegative cutoff and tilt. Each prior may use a different support. -/
theorem sequence_of_admissible (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (C : Coordinates) (ha : Admissible (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
      (asTest (knownRule n hα) (n+2))) {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 ≤ τ) :
    ∃ ρ : ℕ → FinitePrior Alt, Tendsto (fun j => dualRatio n hα ξ τ (ρ j)) atTop (𝓝 0) := by
  by_contra h
  exact inadmissible_of_dual n hα hξ hτ ((dual_iff_no_sequence n hα ξ τ).mpr h) C ha

/-- `lem:positive`. This is the outstanding target for every k≥2.
The distribution χ²₁ defines c⋆ and k = n + 2. -/
def LemmaOne : Prop :=
  ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0 : ℝ) 1) ⦃ξ c τ : ℝ⦄,
    0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1 - α →
    0 < τ → τ < min (1/2) (c/2) → DualBound n hα ξ τ

/-- `thm:main`. For each fixed level one tilt strictly inside the range
of `lem:positive` suffices for all nonnegative agreement cutoffs. -/
theorem known_given_lemma_one (h : LemmaOne) (n : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ C : Coordinates, Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
        (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨c, ⟨hc, he⟩, _⟩ := Calibration.exists_unique_marginal (chiCalibration n) hα
  have ht : 0 < min (1 / 2 : ℝ) (c / 2) := lt_min (by norm_num) (half_pos hc)
  obtain ⟨τ, hτ, hu⟩ := exists_between ht
  exact common_dominator_of_dual n hα hξ hτ.le (h n hα hξ hc he hτ hu)

end CLRT
