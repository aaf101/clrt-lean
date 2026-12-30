module

public import CLRT.SingularityContinuation
public import CLRT.SingularitySum

/-!
# Finite sums in Lemma `lem:singularity`

One continuation of the sum controls the convergence of every integral.
Individual analytic continuations of the summands are unnecessary.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {G : ℂ → ℂ} {x r b M : ℝ}

/-- `lem:singularity` for finitely many different parameter spaces. -/
theorem finite_continuation (μ : ∀ i, Measure (Ω i)) (F : ∀ i, Ω i → ℂ → ℂ)
    (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hm : ∀ i z, AEStronglyMeasurable (fun p => F i p z) (μ i))
    (hc : ∀ i p, ∃ h P, Control (F i p) h P x r b M)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, (∀ i, Integrable (fun p => F i p t) (μ i)) ∧
      (∑ i, ∫ p, F i p t ∂μ i) = G t) :
    ∀ᶠ z in 𝓝 (x:ℂ), (∀ i, Integrable (fun p => F i p z) (μ i)) ∧
      (∑ i, ∫ p, F i p z ∂μ i) = G z := by
  let H (p : Σ i, Ω i) := F p.1 p.2
  have hm' (z : ℂ) : AEStronglyMeasurable (fun p => H p z) (disjoint μ) :=
    (measurable_disjoint μ _).mpr (fun i => hm i z)
  have he' : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => H p t) (disjoint μ) ∧
      (∫ p, H p t ∂disjoint μ) = G t := by
    filter_upwards [he] with t ht
    exact ⟨(integrable_disjoint μ _).mpr ht.1,(integral_disjoint μ _ ht.1).trans ht.2⟩
  filter_upwards [continuation hr hb hM hm' (fun p => hc p.1 p.2) hg he'] with z hz
  have hi := (integrable_disjoint μ _).mp hz.1
  exact ⟨hi,(integral_disjoint μ _ hi).symm.trans hz.2⟩

end CLRT.Singularity

