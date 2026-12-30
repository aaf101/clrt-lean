module

public import CLRT.SmallRays
public import CLRT.AxisAngular
public import CLRT.Classification

/-!
# Connecting Appendices B–D to the infimum in Lemma 1

All quantifiers here are over the original finite priors and tests.
The three analytic obligations are kept distinct, including the
comparison before taking an angular limit. Nothing here assumes a
dominating test or the existence of a separating prior.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Scale

variable {n : ℕ} {α c τ ξ M : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- A putative violation of `lem:positive` obeying `eq:tiny` gives the
subsequence, nuisance weights and normalized evolution of Appendix D.
The axis argument is A²−τs² on every angular ray. -/
theorem Vanishing.prepare (h : Vanishing n hα ξ τ μ A)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (ht : τ < min (1/2) (c/2)) (hM : 3 < M)
    (hz : Tiny n (axisCut n α) μ A) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ Vanishing n hα ξ τ (μ ∘ p) (A ∘ p) ∧
      Tiny n (axisCut n α) (μ ∘ p) (A ∘ p) ∧ Prepared n τ M (μ ∘ p) (A ∘ p) := by
  have hr : AxisAngularSmall n α τ μ A :=
    hz.ray h.growth ((axisCut_eventually n hα).mono (fun _ hx => hx.1)) hτ
  obtain ⟨p,hp,hg⟩ := axis_angular_reduction n hα hc he hτ ht hM h.growth h.positive h.scale hr
  exact ⟨p,hp,h.subseq hp,hz.subseq hp,hg⟩


/-- Appendix C, `eq:tiny`, on a real interval next to zero.
Only a subsequence is needed. -/
def ComparisonStep (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ τ : ℝ) : Prop :=
  ∀ μ A, Vanishing n hα ξ τ μ A →
    ∃ p : ℕ → ℕ, StrictMono p ∧ Tiny n (axisCut n α) (μ ∘ p) (A ∘ p)

/-- `lem:positive`. Given the sector estimate and the comparison in
Appendix C, it suffices to rule out a violation with the normalized
evolution. The initial alternatives, the tilt, and the agreement cutoff
are the ones in the objective. -/
theorem dual_iff_no_prepared (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (ht : τ < min (1/2) (c/2)) (hM : 3 < M)
    (hs : Sector.Estimate n) (hb : ComparisonStep n hα ξ τ) :
    DualBound n hα ξ τ ↔
      ¬ ∃ μ A, Vanishing n hα ξ τ μ A ∧ Tiny n (axisCut n α) μ A ∧ Prepared n τ M μ A := by
  rw [dual_iff_no_vanishing n hα hξ hτ hs]
  constructor
  · rintro h ⟨μ,A,hv,_⟩
    exact h ⟨μ,A,hv⟩
  · rintro h ⟨μ,A,hv⟩
    obtain ⟨p,hp,hz⟩ := hb μ A hv
    obtain ⟨q,_,h'⟩ := (hv.subseq hp).prepare hc he hτ ht hM hz
    exact h ⟨_,_,h'⟩

end CLRT.Scale
