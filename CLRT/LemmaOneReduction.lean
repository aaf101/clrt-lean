module

public import CLRT.WindowUniform

/-!
# Remaining obligations for Lemma 1

Each of the four inputs is stated in terms of the objects occurring in
the indicated appendix. These theorems expose the residual work. Neither
the hypotheses nor the definition of `LemmaOne` are changed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT
open Scale

/-- `eq:tiny` on the real interval of Appendix D. The holomorphic
continuation, its growth bound and the reflected interpolation are now
proved. The only additional input is the real shrinking-box estimate. -/
theorem comparison_of_transfers (n : ℕ) {α ξ τ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hτ : 0 < τ) (hb : BoxEstimates n hα ξ τ) :
    ComparisonStep n hα ξ τ :=
  comparison_of_boxes hτ (calibration_window n hα) hb

/-- `lem:positive`. This is the current pointwise reduction for all
fixed nonnegative cutoffs and all tilts in the open interval. -/
theorem dual_of_bounds (n : ℕ) {α ξ c τ M : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α) (hτ : 0 < τ) (hu : τ < min (1/2) (c/2))
    (hM : 3 < M) (hs : Sector.Estimate n) (hb : BoxEstimates n hα ξ τ)
    (hd : SpectralStep (Real.sqrt (c/τ)) M) (hp : PoleStep n hα ξ c τ M) :
    DualBound n hα ξ τ :=
  dual_of_estimates n hα hξ hc he hτ hu hM hs (comparison_of_transfers n hα hτ hb) hd hp

/-- `lem:positive`. Giving all four inputs produces a proof of the
original target, for every k = n+2, every level and every allowed tilt.
The spectral and pole estimates must hold at the same exponent M. -/
theorem lemma_one_of_bounds
    (hs : ∀ n, Sector.Estimate n)
    (hb : ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0:ℝ) 1) ⦃ξ c τ : ℝ⦄,
      0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1-α →
      0 < τ → τ < min (1/2) (c/2) → BoxEstimates n hα ξ τ)
    (hd : ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0:ℝ) 1) ⦃ξ c τ : ℝ⦄,
      0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1-α →
      0 < τ → τ < min (1/2) (c/2) →
      ∃ M : ℝ, 3 < M ∧ SpectralStep (Real.sqrt (c/τ)) M ∧ PoleStep n hα ξ c τ M) :
    LemmaOne :=
  lemma_one_of_analytic_inputs hs (fun n _ hα => calibration_window n hα) hb hd

/-- `thm:main`, k≥2. For the single-test conclusion one tilt and
one common exponent suffice. The comparison class and quantifier order
are those of the original standardized experiment. -/
theorem known_of_bounds (n : ℕ) {α ξ c τ M : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α) (hτ : 0 < τ) (hu : τ < min (1/2) (c/2))
    (hM : 3 < M) (hs : Sector.Estimate n) (hb : BoxEstimates n hα ξ τ)
    (hd : SpectralStep (Real.sqrt (c/τ)) M) (hp : PoleStep n hα ξ c τ M) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ C : Coordinates, Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
        (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) :=
  common_dominator_of_dual n hα hξ hτ.le
    (dual_of_bounds n hα hξ hc he hτ hu hM hs hb hd hp)

end CLRT
