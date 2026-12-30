module

public import CLRT.AngularMomentChart
public import CLRT.UpperRatioMoment

/-! From the sign-averaged exponential moments of `sec:logproof` to slope coordinates. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CLRT.AngularMixture
open Upper FirstOrder Rates

variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {r : ℝ}

private theorem signedGain_chart (ψ φ : Test (Columns k)) (W : Fin k → ℝ) (y : ℝ) :
    signedGain ψ φ (scale y • W) (chart y ^ 2) =
      (profileGain ψ φ (W,y) + profileGain ψ φ (W,-y)) / 2 := by
  have hp := scale_pos y
  have hx : Real.sqrt (1 - chart y ^ 2) * scale y = 1 := by
    rw [show 1 - chart y ^ 2 = (1 / scale y) ^ 2 by
          unfold chart
          field_simp
          linarith only [scale_sq y],
        Real.sqrt_sq (by positivity),div_mul_cancel₀ _ hp.ne']
  have hy : Real.sqrt (chart y ^ 2) * scale y = |y| := by
    rw [Real.sqrt_sq_eq_abs,chart,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne']
  simp only [signedGain,smul_smul,neg_mul,hy,hx,one_smul,profileGain]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_neg,add_comm]

private def slopeDensity (ψ φ : Test (Columns k)) (c : ℝ) (x : E k) : ℝ :=
  profileGain ψ φ x * Real.exp (c * energy x)

private theorem slope_measurable (ψ φ : Test (Columns k)) (c : ℝ) :
    Measurable (slopeDensity ψ φ c) :=
  (profile_measurable ψ φ).mul
    (show Measurable (fun x : E k => Real.exp (c * energy x)) by
      unfold energy colSq
      fun_prop)

private theorem slope_nonneg (hw : feasible C n hα ψ) (c : ℝ) (x : E (n+2)) :
    0 ≤ slopeDensity ψ (clrtLevel n hα).1 c x :=
  mul_nonneg (profile_nonneg hw x) (Real.exp_pos _).le

private theorem slope_le (hw : feasible C n hα ψ) (c : ℝ) (W : Fin (n+2) → ℝ) (y : ℝ) :
    slopeDensity ψ (clrtLevel n hα).1 c (W,y) ≤
      2 * angularDensity ψ (clrtLevel n hα).1 c (scale y • W,chart y) := by
  simp only [slopeDensity,energy,angularDensity,colSq_smul,scale_sq,signedGain_chart]
  rw [← mul_assoc 2, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (profile_nonneg hw _))
    (Real.exp_pos _).le

private theorem slope_slice (hw : feasible C n hα ψ) (c y : ℝ) :
    (∫⁻ W, ENNReal.ofReal (slopeDensity ψ (clrtLevel n hα).1 c (W,y))) ≤
      2 * ∫⁻ V, ENNReal.ofReal (angularDensity ψ (clrtLevel n hα).1 c (V,chart y)) := by
  have hm : Measurable (fun V => ENNReal.ofReal
      (angularDensity ψ (clrtLevel n hα).1 c (V,chart y))) :=
    ((angularDensity_continuous _ _ _).measurable.comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  refine le_trans ?_ (mul_le_mul_right (scale_integral y hm) 2)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro W
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (slope_le hw c W y)

private theorem band_measure (k : ℕ) (r : ℝ) :
    volume.restrict (band k r) =
      volume.prod (volume.restrict (Icc (-r) r)) := by
  have hs : band k r = (univ : Set (Fin k → ℝ)) ×ˢ Icc (-r) r := by
    ext x
    simp [band,abs_le]
  rw [hs,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

private theorem slope_lintegral (hw : feasible C n hα ψ) (c : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x in band (n+2) r, ENNReal.ofReal (slopeDensity ψ (clrtLevel n hα).1 c x)) ≤
      32 * ∫⁻ p, ENNReal.ofReal (angularDensity ψ (clrtLevel n hα).1 c p)
        ∂angularMeasure (n+2) (chart r ^ 2) := by
  let g := fun t => ∫⁻ V, ENNReal.ofReal (angularDensity ψ (clrtLevel n hα).1 c (V,t))
  have hg : ∀ t, g (-t) = g t := by intro t; simp [g,angularDensity]
  rw [band_measure,lintegral_prod_symm _
    (slope_measurable _ _ _).ennreal_ofReal.aemeasurable,angularMeasure,
    lintegral_prod_symm _ (angularDensity_continuous _ _ _).measurable.ennreal_ofReal.aemeasurable]
  have h := lintegral_mono (μ := volume.restrict (Icc (-r) r)) (slope_slice hw c)
  rw [lintegral_const_mul' _ _ (by norm_num)] at h
  exact h.trans ((mul_le_mul_right (chart_integral g hg hr) 2).trans_eq
    (by rw [← mul_assoc]; norm_num; rfl))

/-- `sec:logproof`. A moment over angles bounds the corresponding moment over the
whole slope band, without a uniform integrability assumption over competitors. -/
theorem ratio_integral (hw : feasible C n hα ψ) (c : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hi : Integrable (angularDensity ψ (clrtLevel n hα).1 c)
      (angularMeasure (n+2) (chart r ^ 2))) :
    IntegrableOn (fun x => profileGain ψ (clrtLevel n hα).1 x * Real.exp (c * energy x))
      (band (n+2) r) ∧
    (∫ x in band (n+2) r, profileGain ψ (clrtLevel n hα).1 x * Real.exp (c * energy x)) ≤
      32 * ∫ V, ∫ t in Ioo 0 (Real.sqrt (chart r ^ 2)),
        angularDensity ψ (clrtLevel n hα).1 c (V,t) := by
  have hb := slope_lintegral hw c hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (angularDensity_nonneg hw c)),
    show (32:ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32)] at hb
  have hs : IntegrableOn (slopeDensity ψ (clrtLevel n hα).1 c) (band (n+2) r) :=
    ⟨(slope_measurable _ _ _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (slope_nonneg hw c))).mpr
        (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ (slope_nonneg hw c)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg (angularDensity_nonneg hw c))),angularMeasure,integral_prod _ hi] at hb
  exact ⟨hs,hb⟩

/-- `sec:logproof`. Per-test angular integrability transfers to every closed slope
band strictly inside the unit interval. -/
theorem AngularIntegrable.ratio_integrable (h : AngularIntegrable C n hα) :
    ∀ ψ, feasible C n hα ψ → ∀ r ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) (1/4),
      IntegrableOn (fun x => profileGain ψ (clrtLevel n hα).1 x * Real.exp (c * energy x))
        (band (n+2) r) :=
  fun ψ hw _ hr c hc => (ratio_integral hw c hr (h _ (chart_mem hr) c hc ψ hw)).1

/-- `sec:logproof`. The uniform slope moment required by the gain bound. -/
theorem AngularMoment.ratioMoment (h : AngularMoment C n hα) : RatioMoment C n hα := by
  intro r hr c hc
  obtain ⟨B,hB,hp⟩ := h _ (chart_mem hr) c hc
  refine ⟨32 * B, by positivity, ?_⟩
  intro ψ hw
  obtain ⟨hi,hb⟩ := hp ψ hw
  obtain ⟨hi',hb'⟩ := ratio_integral hw c hr hi
  exact ⟨hi',hb'.trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

end CLRT.AngularMixture
