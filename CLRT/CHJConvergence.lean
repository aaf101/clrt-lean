module

public import CLRT.CHJQuantile
public import CLRT.CHJConvergenceBoundary

/-!
# Convergence of the changing tests

For Appendix `sec:chjproof`, first compare the changing scores with two
fixed CLRT critical values. Their tail probabilities converge. Bracketing
therefore gives convergence of the conditional quantiles and, away from
the limiting boundary, eventual agreement of the decisions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.CHJ
open Conditional (gaussian)

variable {α : ℝ}

private theorem decision_limit {ι : Type*} {l : Filter ι} {c y : ι → ℝ} {C Y : ℝ}
    (hc : Tendsto c l (𝓝 C)) (hy : Tendsto y l (𝓝 Y)) (hne : Y ≠ C) :
    Tendsto (fun i => if c i < y i then (1:ℝ) else 0) l
      (𝓝 (if C < Y then (1:ℝ) else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hy.eventually_lt hc h] with i hi
    exact (ite_eq_right h.not_gt).trans (ite_eq_right hi.not_gt).symm
  · filter_upwards [hc.eventually_lt hy h] with i hi
    exact (ite_eq_left h).trans (ite_eq_left hi).symm

private theorem tail_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → Columns (n+2) → ℝ) (hf : ∀ i, Measurable (f i))
    (hl : ∀ p, Tendsto (fun i => f i p) l (𝓝 (limitScore p))) (t : Fin (n+2) → ℝ) :
    Tendsto (fun i => (gaussian 0).real {s | limitCut n α t < f i (s,t)}) l (𝓝 α) := by
  let A := fun i => {s | limitCut n α t < f i (s,t)}
  let B := {s | limitCut n α t < limitScore (s,t)}
  have hA (i : ι) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const ((hf i).comp (measurable_id.prodMk measurable_const))
  have hB : MeasurableSet B := by
    have hm : Measurable (fun s => limitScore (s,t)) := by
      unfold limitScore gramPlus colSq colDot
      fun_prop
    exact measurableSet_lt measurable_const hm
  let F := fun i => (A i).indicator (1 : (Fin (n+2) → ℝ) → ℝ)
  let g := B.indicator (1 : (Fin (n+2) → ℝ) → ℝ)
  have hp : ∀ᵐ s ∂gaussian 0, Tendsto (fun i => F i s) l (𝓝 (g s)) := by
    filter_upwards [limit_no_tie n hα t] with s hs
    exact decision_limit tendsto_const_nhds (hl (s,t)) hs
  have hb : ∀ᶠ i in l, ∀ᵐ s ∂gaussian 0, ‖F i s‖ ≤ 1 := by
    refine Eventually.of_forall fun i => ae_of_all _ fun s => ?_
    by_cases h : s ∈ A i <;> simp [F,h]
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun i => (measurable_one.indicator (hA i)).aestronglyMeasurable)
    hb (integrable_const _) hp
  unfold g at h
  simp only [integral_indicator_one (hA _),integral_indicator_one hB] at h
  rw [show (gaussian 0).real B = α from limit_tail n hα t] at h
  exact h

/-- Appendix `sec:chjproof`. At each fixed second column the null
quantiles converge to the CLRT cutoff on the limiting score scale. -/
theorem threshold_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → Columns (n+2) → ℝ) (hf : ∀ i, Measurable (f i)) (ha : ∀ i, Atomless (f i))
    (hl : ∀ p, Tendsto (fun i => f i p) l (𝓝 (limitScore p))) (t : Fin (n+2) → ℝ) :
    Tendsto (fun i => threshold (f i) α t) l
      (𝓝 (Real.sqrt (knownCritical n α (colSq t) + colSq t))) := by
  have hc := (limitCut_continuous n hα t).tendsto
  change Tendsto _ _ (𝓝 (limitCut n α t))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have he : ∀ᶠ β in 𝓝[>] α, β ∈ Ioo α 1 := Ioo_mem_nhdsGT hα.2
    obtain ⟨β,hh,hy⟩ :=
      (he.and ((hc.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hx))).exists
    have hβ : β ∈ Ioo (0:ℝ) 1 := ⟨hα.1.trans hh.1,hh.2⟩
    filter_upwards [(tail_limit n hβ f hf hl t).eventually (lt_mem_nhds hh.1)] with i hi
    exact hy.trans ((lt_threshold_iff (f i) (hf i) (ha i) hα t _).mpr hi)
  · intro x hx
    have he : ∀ᶠ β in 𝓝[<] α, β ∈ Ioo 0 α := Ioo_mem_nhdsLT hα.1
    obtain ⟨β,hh,hy⟩ :=
      (he.and ((hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hx))).exists
    have hβ : β ∈ Ioo (0:ℝ) 1 := ⟨hh.1,hh.2.trans hα.2⟩
    filter_upwards [(tail_limit n hβ f hf hl t).eventually (gt_mem_nhds hh.2)] with i hi
    exact (threshold_lt (f i) (hf i) (ha i) hα t _ hi).trans hy

/-- Appendix `sec:chjproof`. Convergence in mean absolute decision
difference holds at every fixed pair of means, including unaligned ones. -/
theorem rule_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (f : ι → Columns (n+2) → ℝ) (hf : ∀ i, Measurable (f i)) (ha : ∀ i, Atomless (f i))
    (hl : ∀ p, Tendsto (fun i => f i p) l (𝓝 (limitScore p))) (m v : Fin (n+2) → ℝ) :
    Tendsto (fun i => ∫ p, |(rule (f i) (hf i) (ha i) hα).reject p -
      (asTest (knownRule n hα) (n+2)).reject p| ∂columnsLaw m v) l (𝓝 0) := by
  let ψ := fun i => rule (f i) (hf i) (ha i) hα
  let φ := asTest (knownRule n hα) (n+2)
  let F := fun i p => |(ψ i).reject p - φ.reject p|
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) (columnsLaw m v) :=
    Eventually.of_forall fun i =>
      (continuous_abs.measurable.comp ((ψ i).measurable.sub φ.measurable)).aestronglyMeasurable
  have hb : ∀ᶠ i in l, ∀ᵐ p ∂columnsLaw m v, ‖F i p‖ ≤ 1 := by
    refine Eventually.of_forall fun i => ae_of_all _ fun p => ?_
    obtain ⟨ha,hb⟩ := (ψ i).bounds p
    obtain ⟨hc,hd⟩ := φ.bounds p
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F i p from abs_nonneg _)]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hc).trans hb,(sub_le_self _ ha).trans hd⟩
  have hp : ∀ᵐ p ∂columnsLaw m v, Tendsto (fun i => F i p) l (𝓝 0) := by
    filter_upwards [limit_no_tie_columns n hα m v] with p hne
    have h : Tendsto (fun i => (ψ i).reject p) l (𝓝 (φ.reject p)) := by
      unfold φ
      rw [limit_reject]
      exact decision_limit (threshold_limit n hα f hf ha hl p.2) (hl p) hne
    simpa only [sub_self,abs_zero] using (h.sub_const (φ.reject p)).abs
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) (fun _ => 1)
      hm hb (integrable_const _) hp)

end CLRT.CHJ
