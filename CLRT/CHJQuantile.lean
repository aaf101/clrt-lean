module

public import CLRT.CHJQuantileDefs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Conditional null quantiles of the changing score

Appendix `sec:chjproof` first thresholds each finite-radius score at its
conditional null quantile. Absence of atoms is sufficient for exact
size, even if the distribution has gaps. The quantile is measurable
in the conditioning column by its comparison with each fixed cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.CHJ
open Conditional (gaussian)

variable {k : ℕ} {α : ℝ}

private theorem tail_limits (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun x => μ.real (Ioi x)) atBot (𝓝 1) ∧
    Tendsto (fun x => μ.real (Ioi x)) atTop (𝓝 0) := by
  constructor
  · have h := (tendsto_integral_Iic_zero (μ := μ) (f := fun _ => (1:ℝ))
      tendsto_id).const_sub 1
    simp only [setIntegral_const,smul_eq_mul,mul_one,id_eq,sub_zero] at h
    simpa only [← probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic] using h
  · simpa only [setIntegral_const,smul_eq_mul,mul_one,id_eq] using
      (tendsto_integral_Ioi_zero (μ := μ) (f := fun _ => (1:ℝ)) tendsto_id)

private theorem tail_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (fun x => μ.real (Ioi x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContinuousOn (fun y => ∫ _ in Ioi y, (1:ℝ) ∂μ) (Ici (x-1)) :=
    (integrable_const (1:ℝ) (μ := μ)).integrableOn.continuousOn_Ici_primitive_Ioi
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    h.continuousAt (Ici_mem_nhds (by linarith : x-1 < x))

private theorem quantile_spec (g : ℝ → ℝ) (hg : Continuous g) (hm : Antitone g)
    (hl : Tendsto g atBot (𝓝 1)) (hr : Tendsto g atTop (𝓝 0)) (hα : α ∈ Ioo (0:ℝ) 1) :
    let c := sInf {x | g x ≤ α}
    g c = α ∧ ∀ x, c ≤ x ↔ g x ≤ α := by
  intro c
  let S := {x | g x ≤ α}
  obtain ⟨a,ha⟩ := (hl.eventually (lt_mem_nhds hα.2)).exists
  obtain ⟨b,hb⟩ := (hr.eventually (gt_mem_nhds hα.1)).exists
  have hn : S.Nonempty := ⟨b,hb.le⟩
  have hd : BddBelow S := ⟨a,fun x hx => le_of_not_gt fun h =>
    ha.not_ge ((hm h.le).trans hx)⟩
  have hc : g c ≤ α := (isClosed_le hg continuous_const).csInf_mem hn hd
  have he (x : ℝ) : c ≤ x ↔ g x ≤ α :=
    ⟨fun h => (hm h).trans hc,fun h => csInf_le hd h⟩
  refine ⟨le_antisymm hc ?_,he⟩
  apply ge_of_tendsto (hg.continuousAt.continuousWithinAt (s := Iio c))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (not_le.mp fun h => (not_le.mpr hx) ((he x).mpr h)).le

private theorem score_quantile (f : Columns k → ℝ) (hf : Measurable f)
    (ha : Atomless f) (hα : α ∈ Ioo (0:ℝ) 1) (t : Fin k → ℝ) :
    let g := fun x => (gaussian 0).real {s | x < f (s,t)}
    g (threshold f α t) = α ∧ ∀ x, threshold f α t ≤ x ↔ g x ≤ α := by
  intro g
  let μ := (gaussian 0).map (fun s => f (s,t))
  have hm : Measurable (fun s => f (s,t)) := hf.comp (measurable_id.prodMk measurable_const)
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hn : NullSingletonClass μ := by
    constructor
    intro x
    unfold μ
    rw [Measure.map_apply hm (measurableSet_singleton x)]
    have h := ha t x
    rw [ae_iff] at h
    simpa only [Set.preimage,mem_singleton_iff,not_ne_iff] using h
  have he : g = fun x => μ.real (Ioi x) := by
    funext x
    unfold g μ
    rw [Measure.real_def,Measure.real_def,Measure.map_apply hm measurableSet_Ioi]
    rfl
  have hc : Continuous g := he.symm ▸ tail_continuous μ
  have h : Tendsto g atBot (𝓝 1) ∧ Tendsto g atTop (𝓝 0) := by
    rw [he]
    exact tail_limits μ
  exact quantile_spec g hc (fun _ _ h => measureReal_mono fun _ hx => lt_of_le_of_lt h hx)
    h.1 h.2 hα

variable (f : Columns k → ℝ) (hf : Measurable f) (ha : Atomless f)
    (hα : α ∈ Ioo (0:ℝ) 1)

include hf ha hα in
/-- Appendix `sec:chjproof`. The score exceeds the threshold with
probability exactly α at every conditioning value under the null. -/
theorem threshold_spec (t : Fin k → ℝ) :
    (gaussian 0).real {s | threshold f α t < f (s,t)} = α :=
  (score_quantile f hf ha hα t).1

include hf ha hα in
/-- Appendix `sec:chjproof`. Upper bound on the conditional quantile. -/
theorem threshold_le_iff (t : Fin k → ℝ) (x : ℝ) :
    threshold f α t ≤ x ↔ (gaussian 0).real {s | x < f (s,t)} ≤ α :=
  (score_quantile f hf ha hα t).2 x

include hf ha hα in
/-- Appendix `sec:chjproof`. A tail strictly larger than α gives a
strict lower bound on the quantile. -/
theorem lt_threshold_iff (t : Fin k → ℝ) (x : ℝ) :
    x < threshold f α t ↔ α < (gaussian 0).real {s | x < f (s,t)} := by
  rw [← not_le,threshold_le_iff f hf ha hα,not_le]

include hf ha hα in
/-- Appendix `sec:chjproof`. A tail strictly smaller than α gives a
strict upper bound, with no assumption of strictly increasing CDF. -/
theorem threshold_lt (t : Fin k → ℝ) (x : ℝ)
    (h : (gaussian 0).real {s | x < f (s,t)} < α) : threshold f α t < x := by
  refine lt_of_le_of_ne ((threshold_le_iff f hf ha hα t x).mpr h.le) ?_
  rintro rfl
  exact h.ne (threshold_spec f hf ha hα t)

include hf ha hα in
/-- Appendix `sec:chjproof`. The conditional quantile is measurable
as a function of the second column. -/
theorem threshold_measurable : Measurable (threshold f α) := by
  apply measurable_of_Ioi
  intro x
  have he : threshold f α ⁻¹' Ioi x =
      {t | α < (gaussian 0).real {s | x < f (s,t)}} :=
    Set.ext fun t => lt_threshold_iff f hf ha hα t x
  rw [he]
  exact measurableSet_lt measurable_const
    (measurable_measure_prodMk_right (μ := gaussian 0)
      (measurableSet_lt (measurable_const (a := x)) hf)).ennreal_toReal

/-- Appendix `sec:chjproof`. Reject above the conditional null quantile
of the score at the given level. -/
def rule (f : Columns k → ℝ) (hf : Measurable f) (ha : Atomless f)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Test (Columns k) where
  reject p := if threshold f α p.2 < f p then 1 else 0
  measurable := Measurable.ite
    (measurableSet_lt ((threshold_measurable f hf ha hα).comp measurable_snd) hf)
    measurable_const measurable_const
  bounds _ := by split <;> simp

/-- Appendix `sec:chjproof`. The conditional size identity is pointwise
in the second column. -/
theorem rule_conditional (t : Fin k → ℝ) :
    conditionalRejection (rule f hf ha hα) t = α := by
  have hm : Measurable (fun s => f (s,t)) := hf.comp (measurable_id.prodMk measurable_const)
  have hs : MeasurableSet {s | threshold f α t < f (s,t)} :=
    measurableSet_lt measurable_const hm
  exact (integral_indicator_one hs).trans (threshold_spec f hf ha hα t)

/-- Appendix `sec:chjproof`. The threshold test is conditionally similar
under every null distribution of the second column. -/
theorem rule_similar : CondSimilar α (rule f hf ha hα) :=
  fun _ => ae_of_all _ (rule_conditional f hf ha hα)

end CLRT.CHJ
