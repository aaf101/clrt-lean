module

public import CLRT.CHJScoreDef
public import CLRT.Known
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# The boundary of the limiting test

In Appendix `sec:chjproof`, the CLRT thresholds the limiting score at
the square root of the calibrated second axis. The cutoffs at nearby
levels bound the mass on the boundary and bracket the moving quantiles.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.CHJ
open Conditional (gaussian)

variable {k : ℕ} {α : ℝ}

/-- Appendix `sec:chjproof`. Critical value of the limiting score. -/
def limitCut (n : ℕ) (α : ℝ) (t : Fin (n+2) → ℝ) :=
  Real.sqrt (knownCritical n α (colSq t) + colSq t)

private theorem score_measurable : Measurable (limitScore (k := k)) := by
  unfold limitScore gramPlus colSq colDot
  fun_prop

/-- Appendix `sec:chjproof`. Continuity in the level lets us bracket
the limiting cutoff by two arbitrarily close critical values. -/
theorem limitCut_continuous (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (t : Fin (n+2) → ℝ) :
    ContinuousAt (fun β => limitCut n β t) α := by
  have hf : Continuous (fun β : ℝ => (β,max (colSq t) 0)) :=
    continuous_id.prodMk continuous_const
  have hc : ContinuousOn (fun β => knownCritical n β (colSq t)) (Ioo (0:ℝ) 1) :=
    (Calibration.cutoff_joint_continuous (chiCalibration n)).comp hf.continuousOn
      (fun _ h => ⟨h,le_max_right _ _⟩)
  exact ((hc.continuousAt (Ioo_mem_nhds hα.1 hα.2)).add continuousAt_const).sqrt

private theorem limitCut_anti (n : ℕ) (t : Fin (n+2) → ℝ) :
    StrictAntiOn (fun β => limitCut n β t) (Ioo (0:ℝ) 1) := by
  intro β hβ γ hγ h
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < knownCritical n γ (colSq t) :=
    (Calibration.cutoff_spec (chiCalibration n) hγ (le_max_right _ _)).1
  exact Real.sqrt_lt_sqrt (add_nonneg hc.le hq) (add_lt_add_left
    (Calibration.cutoff_strictAnti_level (chiCalibration n) (le_max_right _ _) hβ hγ h) _)

/-- Appendix `sec:chjproof`. The CLRT rejects exactly when the limiting
score exceeds the square root of the calibrated second axis. -/
theorem limit_reject (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (p : Columns (n+2)) :
    (asTest (knownRule n hα) (n+2)).reject p =
      if limitCut n α p.2 < limitScore p then 1 else 0 := by
  rcases p with ⟨s,t⟩
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < knownCritical n α (colSq t) :=
    (Calibration.cutoff_spec (chiCalibration n) hα (le_max_right _ _)).1
  rw [knownRule,clrt_reject]
  exact if_congr (by
    rw [lrStatistic,lt_sub_iff_add_lt,limitCut,limitScore,
      Real.sqrt_lt_sqrt_iff (add_nonneg hc.le hq)]) rfl rfl

/-- Appendix `sec:chjproof`. At every nominal level the limiting score
has the specified upper tail, even at the zero conditioning column. -/
theorem limit_tail (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (t : Fin (n+2) → ℝ) :
    (gaussian 0).real {s | limitCut n α t < limitScore (s,t)} = α := by
  have hq : 0 ≤ colSq t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : conditionalRejection (asTest (knownRule n hα) (n+2)) t = α := by
    rcases hq.eq_or_lt with h₀|hp
    · exact known_clrt_size_zero n hα t h₀.symm
    · exact known_clrt_size_at n hα t hp
  have hm : Measurable (fun s => limitScore (s,t)) :=
    score_measurable.comp (measurable_id.prodMk measurable_const)
  have hs : MeasurableSet {s | limitCut n α t < limitScore (s,t)} :=
    measurableSet_lt measurable_const hm
  rw [← integral_indicator_one hs]
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun s => (limit_reject n hα (s,t)).symm)

/-- Appendix `sec:chjproof`. A tie lies in every rejection band
between α and a larger level β. Its probability is at most β − α. -/
theorem limit_no_tie (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (t : Fin (n+2) → ℝ) :
    ∀ᵐ s ∂gaussian 0, limitScore (s,t) ≠ limitCut n α t := by
  rw [ae_iff]
  simp only [not_ne_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) measureReal_nonneg
  intro ε hε
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min hα.2 (lt_add_of_pos_right α hε))
  have hb : β ∈ Ioo (0:ℝ) 1 := ⟨hα.1.trans hβ,hβ'.trans_le (min_le_left _ _)⟩
  have hc : limitCut n β t < limitCut n α t := limitCut_anti n t hα hb hβ
  let A := fun r => {s | limitCut n r t < limitScore (s,t)}
  have hs : A α ⊆ A β := fun _ h => hc.trans h
  have hm : MeasurableSet (A α) :=
    measurableSet_lt measurable_const (score_measurable.comp (measurable_id.prodMk measurable_const))
  have he : {s | limitScore (s,t) = limitCut n α t} ⊆ A β \ A α :=
    fun _ h => ⟨hc.trans_eq (Eq.symm h),not_lt.mpr (le_of_eq h)⟩
  refine (measureReal_mono he).trans ?_
  rw [measureReal_sdiff hs hm]
  unfold A
  rw [limit_tail n hb,limit_tail n hα]
  linarith only [hβ'.trans_le (min_le_right _ _)]

/-- Appendix `sec:chjproof`. Ties with the limiting cutoff have
probability zero for any two Gaussian means. -/
theorem limit_no_tie_columns (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (m v : Fin (n+2) → ℝ) :
    ∀ᵐ p ∂columnsLaw m v, limitScore p ≠ limitCut n α p.2 := by
  have hw : Measurable (limitCut n α) := by
    have hq : Measurable (colSq (ι := Fin (n+2))) := by unfold colSq; fun_prop
    exact ((knownCritical_measurable n hα).comp hq |>.add hq).sqrt
  have h : ∀ᵐ p ∂(gaussian v).prod (gaussian m),
      limitScore p.swap ≠ limitCut n α p.1 := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · exact ae_of_all _ fun t => (Conditional.gaussian_ac m 0).ae_le (limit_no_tie n hα t)
    · exact (measurableSet_eq_fun (score_measurable.comp measurable_swap)
        (hw.comp measurable_fst)).compl
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

end CLRT.CHJ
