module

public import CLRT.GaussianBoundary
public import CLRT.PoleReduction

/-!
# Lemma 1 and Theorem 1 with the remaining analytic inputs explicit

The target `LemmaOne` in DualSequence is unchanged. Each input below
has its own mathematical statement about the calibration, the objective
comparison, the limiting PDE or the rescaled kernel. This file does
not assert that those inputs are proved.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT
open Scale

/-- `lem:positive`, at one dimension, level, agreement cutoff and tilt.
The bounds and profile are required for one common exponent M > 3. -/
theorem dual_of_estimates (n : ℕ) {α ξ c τ M : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α) (hτ : 0 < τ) (hu : τ < min (1/2) (c/2))
    (hM : 3 < M) (hs : Sector.Estimate n) (hb : ComparisonStep n hα ξ τ)
    (hd : SpectralStep (Real.sqrt (c/τ)) M) (hp : PoleStep n hα ξ c τ M) :
    DualBound n hα ξ τ := by
  apply (dual_iff_no_vanishing n hα hξ hτ hs).mpr
  rintro ⟨μ,A,hv⟩
  obtain ⟨q,hq,ht⟩ := hb μ A hv
  obtain ⟨p,m,f,hp',hm,_,hl,hf,hz⟩ := (hv.subseq hq).extract_evolution ht hc he hτ hu hM
  exact hp.contradiction hc hτ hM hd ((hv.subseq hq).subseq hp') (ht.subseq hp') hm hl hf hz


/-- `thm:main`, for one fixed k≥2 and one fixed level. In contrast
to the all-tilts statement of Lemma 1, one admissible tilt suffices
here. The rule and gain constant precede all the structural parameters. -/
theorem known_of_estimates (n : ℕ) {α ξ c τ M : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) (hc : 0 < c)
    (he : (chiSqLaw 1).real (Iic c) = 1-α) (hτ : 0 < τ) (hu : τ < min (1/2) (c/2))
    (hM : 3 < M) (hs : Sector.Estimate n) (hb : ComparisonStep n hα ξ τ)
    (hd : SpectralStep (Real.sqrt (c/τ)) M) (hp : PoleStep n hα ξ c τ M) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ C : Coordinates, Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀)
        (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) :=
  common_dominator_of_dual n hα hξ hτ.le
    (dual_of_estimates n hα hξ hc he hτ hu hM hs hb hd hp)

/-- The four remaining analytic inputs, with the full quantifier
order of `lem:positive`. The last two share a choice of exponent. -/
def RemainingEstimates : Prop :=
  (∀ n, Sector.Estimate n) ∧
  ∀ (n : ℕ) ⦃α : ℝ⦄ (hα : α ∈ Ioo (0:ℝ) 1) ⦃ξ c τ : ℝ⦄,
    0 ≤ ξ → 0 < c → (chiSqLaw 1).real (Iic c) = 1-α →
    0 < τ → τ < min (1/2) (c/2) →
    ComparisonStep n hα ξ τ ∧ ∃ M : ℝ, 3 < M ∧
      SpectralStep (Real.sqrt (c/τ)) M ∧ PoleStep n hα ξ c τ M

/-- `lem:positive`. All levels, tilts and fixed nonnegative cutoffs.
This is a reduction. A proof of RemainingEstimates is still needed. -/
theorem lemma_one_of_estimates (h : RemainingEstimates) : LemmaOne := by
  intro n α hα ξ c τ hξ hc he hτ hu
  obtain ⟨hb,M,hM,hd,hp⟩ := h.2 n hα hξ hc he hτ hu
  exact dual_of_estimates n hα hξ hc he hτ hu hM (h.1 n) hb hd hp

/-- `thm:main`. The classification for the standardized experiment
under the four remaining analytic inputs. -/
theorem classification_of_estimates (h : RemainingEstimates) (n : ℕ)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates) :
    (¬ Admissible (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀)
      (asTest (levelRule hα n) (n+1))) ↔ 2 ≤ n+1 :=
  classification_given_lemma_one (lemma_one_of_estimates h) n hα C

end CLRT
