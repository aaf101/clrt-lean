module

public import CLRT.ImplicitGraph
public import CLRT.Independence

/-!
# Regularity on the positive calibration curve

Appendix B.1, `lem:exact`. A lower bound on finite differences proves
regularity without differentiating a chi-square density at the origin.
Both coordinates of the complexified curve are semiaxes, so the real
probability at (z,w) is M(z²,w²).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology

namespace CLRT

private theorem chiOne_lower {x y : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real (Ioc (Real.sqrt x) (Real.sqrt y)) ≤
      (chiSqLaw 1).real (Ioc x y) := by
  have hs : Measurable (colSq (ι := Fin 1)) := by unfold colSq; fun_prop
  have h := measurePreserving_eval (α := fun _ => ℝ)
    (fun _ : Fin 1 => gaussianReal 0 1) 0
  unfold Measure.real chiSqLaw
  rw [Measure.map_apply hs measurableSet_Ioc, ← h.measure_preimage measurableSet_Ioc.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro s hs'
  change Real.sqrt x < s 0 ∧ s 0 ≤ Real.sqrt y at hs'
  have hp : 0 < s 0 := (Real.sqrt_nonneg _).trans_lt hs'.1
  have hy : 0 ≤ y := by
    by_contra! h'
    have := hp.trans_le hs'.2
    rw [Real.sqrt_eq_zero_of_nonpos h'.le] at this
    exact lt_irrefl _ this
  simp only [mem_preimage, mem_Ioc, colSq, Fin.sum_univ_one]
  exact ⟨(Real.sqrt_lt hx hp.le).mp hs'.1, (Real.le_sqrt hp.le hy).mp hs'.2⟩


private theorem gauss_slab {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : b ≤ z) :
    (b-a) * gaussianPDFReal 0 1 z ≤ (gaussianReal 0 1).real (Ioc a b) := by
  unfold Measure.real
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun t _ => gaussianPDFReal_nonneg _ _ t))]
  have hi := setIntegral_mono_on (μ := volume)
    (integrableOn_const (μ := volume) (s := Ioc a b) (C := gaussianPDFReal 0 1 z) (by finiteness))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab)] at hi
  apply hi
  intro t ht
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ (ha.trans ht.1.le) (ht.2.trans hz) _)) (by norm_num))

private theorem chiOne_secant {z x y : ℝ}
    (hz : 0 < z) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ z^2) :
    (gaussianPDFReal 0 1 z / (2*z)) * (y-x) ≤
    (chiSqLaw 1).real (Iic y) - (chiSqLaw 1).real (Iic x) := by
  have h₁ := Real.sqrt_le_sqrt hxy
  have h₂ := (Real.sqrt_le_iff.mpr ⟨hz.le, hy⟩)
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic, Iic_sdiff_Iic]
  refine le_trans ?_ ((gauss_slab (Real.sqrt_nonneg _) h₁ h₂).trans (chiOne_lower hx))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h₃ : y-x ≤ (Real.sqrt y - Real.sqrt x) * (2*z) := by
    calc
      _ = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (hx.trans hxy)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr h₁)
  exact (mul_le_mul_of_nonneg_left h₃ (gaussianPDFReal_nonneg 0 1 z)).trans_eq (by ring)

private theorem slab_secant {w v d : ℝ} (hw : 0 < w) (hv : w < v) (h₂ : v ≤ 2*w)
    (hd : w^2/4 < d) :
    (v-w) / (8*w) ≤ (1 - d/v^2) - (1 - d/w^2) := by
  have hv' := hw.trans hv
  have hd' : 1/4 ≤ d/w^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : (v-w)/(2*w) ≤ (v-w)/v :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hv.le) hv' h₂
  have h₃ : 1 ≤ (v+w)/v := (one_le_div hv').mpr (by linarith)
  calc
    _ = (1/4) * ((v-w)/(2*w)) * 1 := by ring
    _ ≤ d/w^2 * ((v-w)/v) * ((v+w)/v) := by
      have := sub_nonneg.mpr hv.le
      have : 0 < d := lt_trans (by positivity) hd
      gcongr
    _ = _ := by field_simp; ring

private theorem slab_bound (n : ℕ) {z w v : ℝ} (hz : 0 < z) (hw : 0 < w) (hv : w < v)
    (h₂ : v ≤ 2*w) {d : ℝ} (hd : 0 ≤ d) :
    (Ioo (w^2 / 4) (w^2 / 2)).indicator
      (fun _ => (gaussianPDFReal 0 1 z / (2*z)) * z^2 / (8*w) * (v-w)) d ≤
    (chiCalibration n).F (z^2 * (1 - d/v^2)) -
      (chiCalibration n).F (z^2 * (1 - d/w^2)) := by
  have h₁ : z^2 * (1 - d/w^2) ≤ z^2 * (1 - d/v^2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (div_le_div_of_nonneg_left hd (by positivity) (pow_le_pow_left₀ hw.le hv.le _)) _)
      (sq_nonneg _)
  by_cases h : d ∈ Ioo (w^2 / 4) (w^2 / 2)
  · rw [indicator_of_mem h]
    have h₃ : 0 ≤ z^2 * (1 - d/w^2) := mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [h.2, sq_nonneg w])))
    have h₄ : z^2 * (1 - d/v^2) ≤ z^2 := mul_le_of_le_one_right (sq_nonneg _)
      (sub_le_self _ (div_nonneg hd (sq_nonneg _)))
    refine le_trans ?_ (chiOne_secant hz h₃ h₁ h₄)
    have h₅ := mul_le_mul_of_nonneg_left (slab_secant hw hv h₂ h.1)
      (mul_nonneg (div_nonneg (gaussianPDFReal_nonneg 0 1 z) (show 0 ≤ 2*z by positivity)) (sq_nonneg z))
    exact le_trans (le_of_eq (by ring)) (h₅.trans_eq (by ring))
  · rw [indicator_of_notMem h]
    exact sub_nonneg.mpr (measureReal_mono (Iic_subset_Iic.mpr h₁))

private theorem chi_integrable (n : ℕ) (z w : ℝ) :
    Integrable (fun d => (chiCalibration n).F (z^2 * (1 - d/w^2))) (chiSqLaw (n+1)) := by
  have h : Continuous (fun d : ℝ => z^2 * (1 - d/w^2)) := by fun_prop
  refine (integrable_const (1:ℝ)).mono'
    ((chiCalibration n).continuous.comp h).aestronglyMeasurable ?_
  filter_upwards with d
  change ‖(chiSqLaw 1).real (Iic _)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Appendix B.1, `lem:exact`. At positive semiaxes the Gaussian
acceptance probability has a linear lower bound on its right increments.
Only the residual slab w²/4 < d < w²/2 is used. -/
theorem calibration_right_lower (n : ℕ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : ℝ, w < v → v ≤ 2*w →
      K * (v-w) ≤ Calibration.M (chiCalibration n) (z^2) (v^2) -
        Calibration.M (chiCalibration n) (z^2) (w^2) := by
  let s := Ioo (w^2/4) (w^2/2)
  let L := (gaussianPDFReal 0 1 z / (2*z)) * z^2 / (8*w)
  have hm : 0 < (chiSqLaw (n+1)).real s :=
    ENNReal.toReal_pos (chiSqLaw_interval n (by positivity)
      (show w^2/4 < w^2/2 by nlinarith)).ne' (measure_ne_top _ _)
  have hl : 0 < L := by
    have := gaussianPDFReal_pos 0 1 z one_ne_zero
    unfold L
    positivity
  refine ⟨_, mul_pos hm hl, ?_⟩
  intro v hv h₂
  unfold Calibration.M
  rw [← integral_sub (chi_integrable n z v) (chi_integrable n z w), mul_assoc, ← smul_eq_mul,
    ← setIntegral_const, ← integral_indicator (show MeasurableSet s from measurableSet_Ioo)]
  exact integral_mono_ae ((integrable_const _).indicator measurableSet_Ioo)
    ((chi_integrable n z v).sub (chi_integrable n z w))
    ((chiSqLaw_nonneg _).mono fun _ hd => slab_bound n hz hw hv h₂ hd)

/-- Appendix B.1, `lem:exact`. Every holomorphic extension that agrees
with the Gaussian probability on positive semiaxes has nonvanishing
vertical derivative along that real locus. -/
theorem deriv_calibration_ne_zero (n : ℕ) {F : ℂ × ℂ → ℂ}
    (hm : ∀ z w : ℝ, 0 < z → 0 < w →
      F (z,w) = ↑(Calibration.M (chiCalibration n) (z^2) (w^2)))
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (ha : AnalyticAt ℂ F (z,w)) :
    deriv (fun s => F (z,s)) (w:ℂ) ≠ 0 := by
  obtain ⟨K,hK,h⟩ := calibration_right_lower n hz hw
  have hf : DifferentiableAt ℂ (fun s => F (z,s)) (w:ℂ) :=
    (ha.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hd := hf.hasDerivAt.real_of_complex.tendsto_slope_zero.mono_left
    (nhdsGT_le_nhdsNE (a := (0:ℝ)))
  have hl : K ≤ (deriv (fun s => F (z,s)) (w:ℂ)).re := by
    apply ge_of_tendsto hd
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hw)] with t ht ht'
    change 0 < t at ht
    change t < w at ht'
    rw [smul_eq_mul, hm _ _ hz (by positivity), hm _ _ hz hw, Complex.ofReal_re,
      Complex.ofReal_re, ← div_eq_inv_mul, le_div_iff₀ ht]
    simpa using h (w+t) (by linarith) (by linarith)
  intro he
  rw [he, Complex.zero_re] at hl
  exact hK.not_ge hl

end CLRT
