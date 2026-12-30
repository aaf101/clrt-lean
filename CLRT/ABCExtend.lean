module

public import CLRT.ABCPart
import Mathlib.Tactic.Linarith

/-!
# Continue all five integrals together in `sec:logproof`

Apply the positive-kernel lemma to the retained regions. The argument
also keeps the identity for the full integrals at each real scale, so
the first possible point of failure would have an open neighborhood
on which both integrability and the identity hold.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Singularity
namespace CLRT.ABC

variable {I : Type} [Fintype I] {X : I → Type} [∀ i, MeasurableSpace (X i)]
    {G : ℂ → ℂ} {x L r b M : ℝ}

def Holds (A : ∀ i, Part (X i)) (G : ℂ → ℂ) (t : ℝ) : Prop :=
  (∀ i, Integrable (fun p => (A i).F p t) (A i).μ) ∧
  (∑ i, ∫ p, (A i).F p t ∂(A i).μ) = G t

private theorem split_sum (A : ∀ i, Part (X i)) (x : ℝ)
    (hi : ∀ i, Integrable (fun p => (A i).F p x) (A i).μ) :
    (∑ i, ∫ p, ((A i).retained p).kernel x ∂(A i).weighted) +
        (∑ i, (A i).discarded x) = ∑ i, ∫ p, (A i).F p x ∂(A i).μ := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (A i).split (hi i)


private theorem step (A : ∀ i, Part (X i))
    (hs : ∀ g : ℂ → ℂ, AnalyticAt ℂ g (x:ℂ) →
      (∀ᶠ t : ℝ in 𝓝[<] x,
        (∀ i, Integrable (fun p => ((A i).retained p).kernel t) (A i).weighted) ∧
        (∑ i, ∫ p, ((A i).retained p).kernel t ∂(A i).weighted) = g t) →
      ∀ᶠ z in 𝓝 (x:ℂ),
        (∀ i, Integrable (fun p => ((A i).retained p).kernel z) (A i).weighted) ∧
        (∑ i, ∫ p, ((A i).retained p).kernel z ∂(A i).weighted) = g z)
    (hg : AnalyticAt ℂ G (x:ℂ)) (ht : ∀ i, (A i).Tails x)
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, Holds A G t) :
    ∀ᶠ t : ℝ in 𝓝 x, Holds A G t := by
  have ht' := fun i => ht i (he.mono (fun _ h => h.1 i))
  let g := fun z => G z - ∑ i, (A i).discarded z
  have ha : AnalyticAt ℂ g (x:ℂ) :=
    hg.sub (Finset.analyticAt_fun_sum _ fun i _ => (ht' i).1)
  have h := hs g ha (by
    filter_upwards [he] with t hh
    refine ⟨fun i => ((A i).retained_iff t).mpr ((hh.1 i).integrableOn),?_⟩
    exact eq_sub_iff_add_eq.mpr ((split_sum A t hh.1).trans hh.2))
  filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually h,
    eventually_all.mpr (fun i => (ht' i).2)] with t h' hd
  have hi := fun i => (A i).join (h'.1 i) (hd i)
  exact ⟨hi,(split_sum A t hi).symm.trans (eq_sub_iff_add_eq.mp h'.2)⟩

private theorem propagate {P : ℝ → Prop} (hi : ∀ᶠ t in 𝓝[<] (1:ℝ), P t)
    (hs : ∀ x ∈ Icc (1:ℝ) L, (∀ᶠ t : ℝ in 𝓝[<] x, P t) → ∀ᶠ t : ℝ in 𝓝 x, P t) :
    ∀ x ∈ Icc (1:ℝ) L, P x := by
  intro x hx
  by_contra hp
  let E := {t ∈ Icc (1:ℝ) L | ¬ P t}
  have hn : E.Nonempty := ⟨x,hx,hp⟩
  have hl : BddBelow E := ⟨1,fun _ ht => ht.1.1⟩
  have hc := csInf_mem_closure hn hl
  have hq : sInf E ∈ Icc (1:ℝ) L := closure_minimal (show E ⊆ Icc 1 L from fun _ ht => ht.1) isClosed_Icc hc
  have he : ∀ᶠ t in 𝓝[<] (sInf E), P t := by
    rcases hq.1.eq_or_lt with h|h
    · rwa [← h]
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)] with t ht h₁
    have ht' : t < sInf E := ht
    by_contra hh
    exact (not_le.mpr ht') (csInf_le hl (show t ∈ E from ⟨⟨h₁.le,ht'.le.trans hq.2⟩,hh⟩))
  obtain ⟨_,ht,hh⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually (hs _ hq he)).exists
  exact ht.2 hh

/-- `sec:logproof` following `lem:singularity`. Extension of the
original equality, including absolute convergence of every individual
integral at every real scale. The two tail estimates must hold whenever
the original integral converges just to the left of the center. -/
theorem extend (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) (hL : L ≤ 2) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ 0 < P₀ ∧
      ∀ {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
        (A : ∀ i, Part (Y i)) (G : ℂ → ℂ),
      (∀ x ∈ Icc (1:ℝ) L, AnalyticAt ℂ G (x:ℂ)) →
      (∀ x ∈ Icc (1:ℝ) L, ∀ i, ∀ p ∈ (A i).keep, ((A i).T p).Regular x r b M δ P₀) →
      (∀ x ∈ Icc (1:ℝ) L, ∀ i, (A i).Tails x) →
      (∀ᶠ t in 𝓝[<] (1:ℝ), Holds A G t) →
      ∀ t ∈ Icc (1:ℝ) L, Holds A G t := by
  obtain ⟨δ,P₀,hδ,hP,hs⟩ := lemma_singularity hr hb hM
  refine ⟨δ,P₀,hδ,hP,?_⟩
  intro ι _ Y _ A g hg hk ht hi
  apply propagate hi
  intro x hx
  apply step A _ (hg x hx) (ht x hx)
  intro g'
  exact hs x ⟨hx.1,hx.2.trans hL⟩ (fun i => (A i).weighted)
    (fun i => (A i).retained) g' (fun i p => hk x hx i p p.property)

end CLRT.ABC
