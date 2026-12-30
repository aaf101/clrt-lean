module

public import CLRT.SingularityFamily
public import CLRT.SingularityRestriction
public import CLRT.SingularityMeasurable

/-!
# The continuation lemma for large positive kernels

Appendix `sec:logproof`, `lem:singularity`. Work locally at the real
endpoint. A Taylor recurrence from the scaled logarithmic derivative
gives positivity above a linear threshold in the order. On the
remaining region the cost of taking absolute values grows geometrically.
The continuation of the sum therefore gives convergence of each
individual integral on a larger neighborhood.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {G : ℂ → ℂ} {x r b M : ℝ}

private theorem finite_local (μ : ∀ i, Measure (Ω i)) (F : ∀ i, Ω i → ℂ → ℂ)
    (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hc : ∀ i p, ∃ h P, Control (F i p) h P x r b M)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, (∀ i, Integrable (fun p => F i p t) (μ i)) ∧
      (∑ i, ∫ p, F i p t ∂μ i) = G t) :
    ∀ᶠ z in 𝓝 (x:ℂ), (∀ i, Integrable (fun p => F i p z) (μ i)) ∧
      (∑ i, ∫ p, F i p z ∂μ i) = G z := by
  let H (p : Σ i, Ω i) := F p.1 p.2
  have he' : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => H p t) (disjoint μ) ∧
      (∫ p, H p t ∂disjoint μ) = G t := by
    filter_upwards [he] with t ht
    exact ⟨(integrable_disjoint μ _).mpr ht.1,(integral_disjoint μ _ ht.1).trans ht.2⟩
  have ha (p) : AnalyticOnNhd ℂ (H p) (closedBall (x:ℂ) r) := by
    obtain ⟨_,_,hp⟩ := hc p.1 p.2
    exact hp.analytic
  have hm := measurable_extension hr ha (μ := disjoint μ)
    (he'.mono fun _ h => h.1.aestronglyMeasurable)
  filter_upwards [restricted_continuation hr hb hM hm (fun p => hc p.1 p.2) hg he'] with z hz
  have hi := (integrable_disjoint μ _).mp hz.1
  exact ⟨hi,(integral_disjoint μ _ hi).symm.trans hz.2⟩


/-- `lem:singularity`. The small-angle cutoff δ and the lower bound P₀
are uniform over the endpoint, the number of integrals, their positive
measures and the choice of kernels subject to the given common bounds.
Only the sum is assumed to have an analytic continuation. In particular,
the integral of every summand converges on a real interval to the right. -/
theorem lemma_singularity (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ 0 < P₀ ∧ ∀ x ∈ Icc (1:ℝ) 2,
    ∀ {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
      (μ : ∀ i, Measure (X i)) (T : ∀ i, X i → Term) (G : ℂ → ℂ),
      (∀ i p, (T i p).Regular x r b M δ P₀) → AnalyticAt ℂ G (x:ℂ) →
      (∀ᶠ t : ℝ in 𝓝[<] x, (∀ i, Integrable (fun p => (T i p).kernel t) (μ i)) ∧
        (∑ i, ∫ p, (T i p).kernel t ∂μ i) = G t) →
      ∀ᶠ z in 𝓝 (x:ℂ), (∀ i, Integrable (fun p => (T i p).kernel z) (μ i)) ∧
        (∑ i, ∫ p, (T i p).kernel z ∂μ i) = G z := by
  obtain ⟨δ,P₀,d,β,A,hδ,h₀,hd,hβ,hA,h⟩ := kernel_control hr hb hM
  refine ⟨δ,P₀,hδ,h₀,?_⟩
  intro x hx I _ X _ μ T G ht hg he
  apply finite_local μ (fun i p => (T i p).kernel) hd hβ hA _ hg he
  intro i p
  obtain ⟨g,hg'⟩ := h x hx (T i p) (ht i p)
  exact ⟨g,(T i p).P,hg'⟩

end CLRT.Singularity

