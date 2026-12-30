module

public import CLRT.CHJLimitGeometry
public import CLRT.CHJScoreBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT.CHJ
open Conditional (gaussian)

variable {k : ℕ}

private theorem normal_open : (gaussianReal 0 1).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x,hx⟩ hμ
  exact (volume.measure_pos_of_mem_nhds (hU.mem_nhds hx)).ne'
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero hμ)

private theorem mix_open {s : Set (ℝ × (Fin k → ℝ))} (hs : IsOpen s) (β : ℝ)
    (u : Fin k → ℝ) (hu : colSq u = 1) (h : (β,u) ∈ s) : 0 < mix k s := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := normal_open
  have : (gaussian (0 : Fin k → ℝ)).IsOpenPosMeasure := by
    change (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).IsOpenPosMeasure
    infer_instance
  have hc : ContinuousAt direction u := by
    have hl : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
    exact (hl.sqrt.continuousAt.inv₀ (by simp [hu])).smul continuousAt_id
  have hp : ContinuousAt (Prod.map (id : ℝ → ℝ) direction) (β,u) :=
    continuous_fst.continuousAt.prodMk (hc.comp (f := Prod.snd) (x := (β,u)) continuous_snd.continuousAt)
  have he : mix k = ((gaussianReal 0 1).prod (gaussian 0)).map
      (Prod.map (id : ℝ → ℝ) direction) := by
    rw [← Measure.map_prod_map _ _ measurable_id direction_measurable,Measure.map_id]
    rfl
  rw [he,Measure.map_apply (measurable_id.prodMap direction_measurable) hs.measurableSet]
  apply Measure.measure_pos_of_mem_nhds _ (x := (β,u))
  apply hp
  apply hs.mem_nhds
  simpa [direction,hu] using h

/-- `sec:chjproof`. Every strict lower approximation to the limiting
score is exceeded on a set of positive prior probability independent of R. -/
theorem level_mass (j : Fin k) (δ : ℝ) (y : Columns k) {r : ℝ} (hr : r < limitScore y) :
    0 < (mix k).real {p | r < exponent δ y p} := by
  obtain ⟨β,u,hu,he⟩ := projection_near j (prior δ) y.1 y.2 hr
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  exact mix_open (isOpen_lt continuous_const (exponent_continuous δ y)) β u hu he

private theorem score_lower (j : Fin k) (δ : ℝ) (y : Columns k) (r : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    (mix k).real {p | r < exponent δ y p} * Real.exp (R*r) ≤ score δ R y := by
  have hm : MeasurableSet {p | r < exponent δ y p} :=
    (isOpen_lt continuous_const (exponent_continuous δ y)).measurableSet
  rw [← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _).integrableOn
    (score_int j δ R y).integrableOn hm (fun _ hp => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hp) hR))).trans
        (setIntegral_le_integral (score_int j δ R y)
          (ae_of_all _ fun _ => (Real.exp_pos _).le))

/-- `sec:chjproof`. The scaled log mixture score converges pointwise
to the square root of the larger Gram eigenvalue. -/
theorem logScore_tendsto (j : Fin k) (δ : ℝ) (y : Columns k) :
    Tendsto (fun R => logScore δ R y) atTop
      (𝓝 (Real.sqrt (gramPlus (colSq y.1) (colSq y.2) (colDot y.1 y.2)))) := by
  change Tendsto _ atTop (𝓝 (limitScore y))
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨s,hrs,hs⟩ := exists_between hr
    let m := (mix k).real {p | s < exponent δ y p}
    have hm : 0 < m := level_mass j δ y hs
    have ht : Tendsto (fun R : ℝ => Real.log m / R + s) atTop (𝓝 s) := by
      simpa only [zero_add,id_eq] using (tendsto_id.const_div_atTop (Real.log m)).add_const s
    filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (lt_mem_nhds hrs)] with R hR hh
    refine lt_of_lt_of_le hh ?_
    have he := Real.log_le_log (mul_pos hm (Real.exp_pos _)) (score_lower j δ y s hR.le)
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at he
    simpa only [logScore,add_div,mul_div_cancel_left₀ _ hR.ne'] using
      div_le_div_of_nonneg_right he hR.le
  · intro r hr
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    apply lt_of_le_of_lt _ hr
    have he := Real.log_le_log (score_pos j δ R y) (score_le j δ R y hR.le)
    rw [Real.log_exp] at he
    exact (div_le_iff₀' hR).mpr he

end CLRT.CHJ
