module

public import CLRT.SwitchLaw
public import CLRT.SwitchCalibration
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Switch
open Oracle Conditional

private def accept (z : ℝ) := (Iic z).indicator (1 : ℝ → ℝ)

private theorem ordered_gap {z w : ℝ} (hle : w ≤ z) :
    (∫ x, |accept z x - accept w x| ∂chiSqLaw 1) = |F z - F w| := by
  have hi (a : ℝ) : Integrable (accept a) (chiSqLaw 1) :=
    (integrable_const 1).indicator measurableSet_Iic
  have h : accept w ≤ accept z :=
    indicator_le_indicator_of_subset (Iic_subset_Iic.mpr hle) (fun _ => zero_le_one)
  have hf (a : ℝ) : (∫ x, accept a x ∂chiSqLaw 1) = F a :=
    integral_indicator_one measurableSet_Iic
  have hF : F w ≤ F z := measureReal_mono (Iic_subset_Iic.mpr hle)
  rw [abs_of_nonneg (sub_nonneg.mpr hF),← hf,← hf,← integral_sub (hi z) (hi w)]
  exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (sub_nonneg.mpr (h x)))

private theorem accept_gap (z w : ℝ) :
    (∫ x, |accept z x - accept w x| ∂chiSqLaw 1) = |F z - F w| := by
  rcases le_total w z with h|h
  · exact ordered_gap h
  · rw [abs_sub_comm,← ordered_gap h]
    exact integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)

private def gap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) (p : ℝ × ℝ) :=
  |accept (Rates.boundary (knownCritical n α) q p.2) p.1 - accept ((zStar hα)^2) p.1|

private theorem gap_measurable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    Measurable (gap n hα q) := by
  unfold gap accept
  simp only [indicator,mem_Iic,Pi.one_apply]
  have hb : Measurable (fun p : ℝ × ℝ => Rates.boundary (knownCritical n α) q p.2) := by
    unfold Rates.boundary
    fun_prop
  simp_rw [← Real.norm_eq_abs]
  apply Measurable.norm
  exact (Measurable.ite (measurableSet_le measurable_fst hb) measurable_const
    measurable_const).sub (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_const measurable_const)

private theorem gap_integrable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    Integrable (gap n hα q) ((chiSqLaw 1).prod (chiSqLaw (n+1))) := by
  refine Integrable.of_bound (gap_measurable n hα q).aestronglyMeasurable 1
    (ae_of_all _ fun p => ?_)
  simp only [Real.norm_eq_abs,gap,abs_abs,accept,indicator,Pi.one_apply]
  split <;> split <;> simp

private theorem pointwise (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (S T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    |(asTest (knownRule n hα) (n+2)).reject (S,T) - (lm (n+2) hα).reject (S,T)| =
      gap n hα (colSq T) ((colDot (lineUnit T) S)^2,perp (lineUnit T) S) := by
  have hc : 0 < knownCritical n α (colSq T) :=
    FirstOrder.cutoff_positive (n+1) hα (colSq T)
  rw [knownRule,clrt_reject]
  simp only [lm,gap,accept,indicator,Pi.one_apply,mem_Iic,Rates.boundary,← not_le,ite_not,
    Oracle.line_acceptance S T hq hc]
  split <;> split <;> simp

/-- `prop:switch`. Conditional on any nonzero T, disagreement is the
absolute difference of the chi-square CDF values at the CLRT and LM
cutoffs, averaged over an independent residual. -/
theorem conditional_formula (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    (∫ S, |(asTest (knownRule n hα) (n+2)).reject (S,T) -
      (lm (n+2) hα).reject (S,T)| ∂gaussian 0) = conditional n hα (colSq T) := by
  let v := lineUnit T
  let p := fun S => ((colDot v S)^2,perp v S)
  have hm : Measurable p := by unfold p perp colSq colDot; fun_prop
  trans ∫ S, gap n hα (colSq T) (p S) ∂gaussian 0
  · exact integral_congr_ae (ae_of_all _ fun S => pointwise n hα S T hq)
  rw [← integral_map_of_stronglyMeasurable hm (gap_measurable n hα (colSq T)).stronglyMeasurable,
    show (gaussian 0).map p = (chiSqLaw 1).prod (chiSqLaw (n+1)) from
      joint_squares v (lineUnit_unit T hq),integral_prod_symm _ (gap_integrable n hα _)]
  exact integral_congr_ae (ae_of_all _ fun d =>
    accept_gap (Rates.boundary (knownCritical n α) (colSq T) d) ((zStar hα)^2))

end CLRT.Switch
