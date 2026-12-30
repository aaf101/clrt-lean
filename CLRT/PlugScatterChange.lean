module

public import CLRT.PlugScatterVolume
public import CLRT.PlugVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total scatter and projected Gram change in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

private def fiber (S : Mat) : Set Mat := {A | A ∈ pd ∧ S-A ∈ pd}

private theorem fiber_measurable (S : Mat) : MeasurableSet (fiber S) :=
  pd_measurable.inter (pd_measurable.preimage (measurable_const.sub measurable_id))

private theorem change_sum {f : Mat → Mat → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ A in pd, ∫⁻ B in pd, f A B) = ∫⁻ S in pd, ∫⁻ A in fiber S, f A (S-A) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure Mat) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let H := fun A S : Mat => (fiber S).indicator (fun X => f X (S-X)) A
  have hm : Measurable (Function.uncurry H) := by
    change Measurable ({p : Mat × Mat | p.1 ∈ pd ∧ p.2-p.1 ∈ pd}.indicator
      (fun p => f p.1 (p.2-p.1)))
    exact (hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).indicator
      ((pd_measurable.preimage measurable_fst).inter
        (pd_measurable.preimage (measurable_snd.sub measurable_fst)))
  have he : pd.indicator (fun A => ∫⁻ B in pd, f A B) = fun A => ∫⁻ S, H A S := by
    funext A
    rw [← lintegral_add_left_eq_self (H A) A]
    by_cases ha : A ∈ pd
    · rw [indicator_of_mem ha,← lintegral_indicator pd_measurable]
      apply lintegral_congr
      intro B
      by_cases hb : B ∈ pd <;> simp [H,indicator,fiber,ha,hb]
    simp [H,indicator,fiber,ha]
  rw [← lintegral_indicator pd_measurable,he,lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_indicator pd_measurable]
  apply lintegral_congr
  intro S
  by_cases hs : S ∈ pd
  · rw [indicator_of_mem hs,← lintegral_indicator (fiber_measurable S)]
  rw [indicator_of_notMem hs]
  have hz (A : Mat) : A ∉ fiber S := fun h => hs (by
    have h' := pd_add h.1 h.2
    rwa [add_sub_cancel] at h')
  simp [H,hz]


private theorem expand_slice (hS : S ∈ pd) {f : Mat → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A in fiber S, f A) =
      ∫⁻ K in domain, ENNReal.ofReal (det S * √(det S)) * f (expand S K) := by
  have hm : Measurable (expand S) :=
    expand_measurable.comp (measurable_const.prodMk measurable_id)
  have hd : 0 < det S := hS.2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hf hm,
    expand_volume hS,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_mul]
  rfl

/-- `sec:pluglik`. Fubini, translation and fixed-scatter congruence
give the joint change of variables for nonnegative integrands. -/
theorem gram_change {f : Mat → Mat → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ A in pd, ∫⁻ B in pd, f A B) =
      ∫⁻ S in pd, ∫⁻ K in domain,
        ENNReal.ofReal (det S * √(det S)) * f (expand S K) (S-expand S K) := by
  rw [change_sum hf]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem pd_measurable] with S hs
  exact expand_slice hs (f := fun A => f A (S-A))
    (hf.comp (measurable_id.prodMk (measurable_const.sub measurable_id)))

end CLRT.Plug
