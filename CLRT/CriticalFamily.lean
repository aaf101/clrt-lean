module

public import CLRT.CriticalInterior
import Mathlib.Tactic.Ring

/-!
# Endpoint continuation for a finite collection of angular integrals

The original zero-angle identity supplies the boundary value. The
regularized identity supplies the analytic continuation needed in
`sec:rapid`. Neither assumes integrability to the right of one.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.ABC CLRT.Singularity
namespace CLRT.Critical

variable {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
  {s G : ℂ → ℂ} {v r b M δ P₀ : ℝ} {z : ℂ}

theorem renorm_sum (a : ℂ) (v : ℝ) (g : ι → ℝ → ℂ)
    (hi : ∀ i, IntegrableOn (fun x : ℝ => (x:ℂ)^a * (g i x - g i 0)) (Ioc 0 v)) :
    (∑ i, renorm a v (g i)) = renorm a v (fun x => ∑ i, g i x) := by
  simp only [renorm,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib]

variable (A : ∀ i, Piece (X i) s v)

def remainder (A : ∀ i, Piece (X i) s v) (G : ℂ → ℂ) (z : ℂ) :=
  G z - ∑ i, (A i).tail z

theorem sum_total (hi : ∀ i, (A i).Left z) :
    (∑ i, (A i).total z) = renorm (s z) v (fun x => ∑ i, (A i).angular z x) := by
  simp_rw [fun i => (hi i).total.1]
  exact renorm_sum _ _ _ (fun i => (hi i).total.2)

private theorem plain_limit (hv : 0 < v) (hs : AnalyticAt ℂ s 1) (hs' : s 1 = -1)
    (ha : ∀ i, (A i).Valid r b M δ P₀)
    (hl : Tendsto (fun t : ℝ => ∑ i, (A i).angular t 0) (𝓝[<] 1) (𝓝 (G 1))) :
    Tendsto (fun t : ℝ => ∑ i, ∫ p, ((A i).plain.retained p).kernel t ∂(A i).plain.weighted)
      (𝓝[<] 1) (𝓝 (remainder A G 1)) := by
  have hd := tendsto_finsetSum Finset.univ
    (fun i _ => (A i).limit_discarded hv hs hs' (ha i).1)
  refine (hl.sub hd).congr' ?_
  filter_upwards [eventually_all.mpr fun i => (ha i).1.left] with t ht
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (eq_sub_of_add_eq ((A i).plain.split (z := t) (ht i).2.1)).symm

private theorem at_zero (hv : 0 < v) (hs : AnalyticAt ℂ s 1) (hs' : s 1 = -1)
    (h : Cutoffs 1 r b M δ P₀) (ha : ∀ i, (A i).Valid r b M δ P₀)
    (hl : Tendsto (fun t : ℝ => ∑ i, (A i).angular t 0) (𝓝[<] 1) (𝓝 (G 1))) :
    (∀ i, Integrable (fun p => ((A i).plain.retained p).kernel 1) (A i).plain.weighted) ∧
    (∑ i, ∫ p, ((A i).plain.retained p).kernel 1 ∂(A i).plain.weighted) = remainder A G 1 := by
  let μ := fun i => (A i).plain.weighted
  let T (p : Σ i, (A i).plain.keep) := (A p.1).plain.retained p.2
  obtain ⟨d,β,H,hd,hβ,hc⟩ := h.control
  have hr (p) := hc (T p) ((ha p.1).2.1 p.2 p.2.2)
  have hi : ∀ᶠ t : ℝ in 𝓝[<] 1,
      ∀ i, Integrable (fun p => ((A i).plain.retained p).kernel t) (μ i) := by
    filter_upwards [eventually_all.mpr fun i => (ha i).1.left] with t ht
    exact fun i => ((A i).plain.retained_iff t).mpr (ht i).2.1.integrableOn
  have he := endpoint (μ := disjoint μ) (F := fun p => (T p).kernel) hd hβ hr
    (hi.mono fun t ht => (integrable_disjoint μ _).mpr ht)
    ((plain_limit A hv hs hs' ha hl).congr' (hi.mono
      fun t ht => (integral_disjoint μ (fun p => (T p).kernel t) ht).symm))
  rw [Complex.ofReal_one] at he
  have hi' := (integrable_disjoint μ _).mp he.1
  exact ⟨hi',(integral_disjoint μ _ hi').symm.trans he.2⟩

private theorem edge_data (hv : 0 < v) (hs : AnalyticAt ℂ s 1) (hs' : s 1 = -1)
    (h : Cutoffs 1 r b M δ P₀) (ha : ∀ i, (A i).Valid r b M δ P₀)
    (hl : Tendsto (fun t : ℝ => ∑ i, (A i).angular t 0) (𝓝[<] 1) (𝓝 (G 1)))
    (he : ∀ᶠ t : ℝ in 𝓝[<] 1, (∑ i, (A i).total t) = G t) :
    (∀ i, Integrable (fun p => ((A i).adjusted.retained p).kernel 1) (A i).adjusted.weighted) ∧
    (∑ i, ∫ p, ((A i).adjusted.retained p).kernel 1 ∂(A i).adjusted.weighted) =
      remainder A G 1 ∧
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      (∀ i, Integrable (fun p => ((A i).adjusted.retained p).kernel t)
        (A i).adjusted.weighted) ∧
      (∀ i, Integrable (fun p => ((A i).interior.retained p).kernel t)
        (A i).interior.weighted) ∧
      (∑ i, ∫ p, ((A i).adjusted.retained p).kernel t ∂(A i).adjusted.weighted) +
        ((t:ℂ)-1)*(∑ i, ∫ p, ((A i).interior.retained p).kernel t ∂(A i).interior.weighted) =
          remainder A G t := by
  obtain ⟨hi,hi'⟩ := at_zero A hv hs hs' h ha hl
  have heq (i) : (fun p => ((A i).adjusted.retained p).kernel 1) =
      (fun p => ((A i).plain.retained p).kernel 1) :=
    funext fun p => ((A i).agree _ p.2).symm
  refine ⟨fun i => (heq i).symm ▸ hi i,?_,?_⟩
  · simp only [heq]
    exact hi'
  filter_upwards [he,eventually_all.mpr fun i => Piece.split_left hs' h (ha i) (hi i)] with t ht hq
  refine ⟨fun i => (hq i).1,fun i => (hq i).2.1,?_⟩
  rw [remainder,← ht,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => eq_sub_of_add_eq (hq i).2.2)

/-- Continue all five contributions in the threshold argument.
Absolute convergence of the adjusted endpoint terms to the right
of one is enough for the subsequent loss comparison. -/
theorem extend_family (hv : 0 < v) (hs : AnalyticAt ℂ s 1) (hs' : s 1 = -1)
    (h : Cutoffs 1 r b M δ P₀) (ha : ∀ i, (A i).Valid r b M δ P₀)
    (hg : AnalyticAt ℂ G 1)
    (hl : Tendsto (fun t : ℝ => ∑ i, (A i).angular t 0) (𝓝[<] 1) (𝓝 (G 1)))
    (he : ∀ᶠ t : ℝ in 𝓝[<] 1, (∑ i, (A i).total t) = G t) :
    ∀ᶠ z in 𝓝 (1:ℂ), ∀ i, IntegrableOn (fun p => ((A i).d p:ℂ)^(s z+1) * (A i).g p z 0)
      (A i).B (A i).μ := by
  let μ := fun i => (A i).adjusted.weighted
  let ν := fun i => (A i).interior.weighted
  let U (p : Σ i, (A i).adjusted.keep) := (A p.1).adjusted.retained p.2
  let V (p : Σ i, (A i).interior.keep) := (A p.1).interior.retained p.2
  have hu (p) : (U p).Regular 1 r b M δ P₀ := (ha p.1).2.2.1 p.2 p.2.2
  have hw (p) : (V p).Regular 1 r b M δ P₀ := (ha p.1).2.2.2 p.2 p.2.2
  have hh : AnalyticAt ℂ (remainder A G) 1 :=
    hg.sub (Finset.analyticAt_fun_sum _ fun i _ => (A i).analytic_tail hs (ha i).1)
  obtain ⟨hi,hi',ht⟩ := edge_data A hv hs hs' h ha hl he
  have : SFinite (disjoint μ) := by unfold disjoint μ; infer_instance
  have hu' := (integrable_disjoint μ (fun p => (U p).kernel 1)).mpr hi
  have hl' := (integral_disjoint μ (fun p => (U p).kernel 1) hi).trans hi'
  have hk := h.extend (disjoint μ) (disjoint ν) U V (remainder A G) hu hw
  rw [Complex.ofReal_one] at hk
  have hb := hk hh hu' hl' (by
    filter_upwards [ht] with t hp
    refine ⟨(integrable_disjoint μ _).mpr hp.1,(integrable_disjoint ν _).mpr hp.2.1,?_⟩
    rw [integral_disjoint μ _ hp.1,integral_disjoint ν _ hp.2.1]
    exact hp.2.2)
  filter_upwards [hb] with z hz
  intro i
  exact ((A i).adjusted.retained_iff z).mp ((integrable_disjoint μ _).mp hz.1 i)

end CLRT.Critical
