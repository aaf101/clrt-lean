module

public import CLRT.AnalyticAverage
public import CLRT.ChiScaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The residual radial distribution in the continuation argument

Appendix B.1, `lem:exact`. In semiaxis coordinates the residual CDF
has an entire extension. The Gaussian scaling identity transports
strict positivity of one radial derivative to every positive radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric

namespace CLRT

/-- The entire extension of G(w²) on positive real w. Integrating over
the fixed unit interval avoids fractional powers at zero. -/
def radialCDF (n : ℕ) (w : ℂ) : ℂ :=
  w^(n+1) * ∫ x in Icc (0:ℝ) 1,
    Complex.exp ((1-w^2)*((x:ℂ)/2)) ∂chiSqLaw (n+1)

@[simp] theorem radialCDF_zero (n : ℕ) : radialCDF n 0 = 0 := by
  simp [radialCDF]

theorem radialCDF_analytic (n : ℕ) (w : ℂ) : AnalyticAt ℂ (radialCDF n) w := by
  let f : ℂ → ℝ → ℂ := fun z x => Complex.exp ((1-z^2)*((x:ℂ)/2))
  have h : AnalyticOnNhd ℂ (fun z => ∫ x in Icc (0:ℝ) 1, f z x ∂chiSqLaw (n+1)) univ := by
    apply analytic_integral_on isOpen_univ
    · intro z
      exact (show Continuous (f z) by unfold f; fun_prop).aestronglyMeasurable
    · intro x
      exact (show Differentiable ℂ (fun z => f z x) by unfold f; fun_prop).differentiableOn
    · intro z _
      have hc : Continuous (fun p : ℂ × ℝ => f p.1 p.2) := by unfold f; fun_prop
      obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
        (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨fun _ => C,integrable_const _,closedBall z 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact fun y hy => hC (y,x) ⟨hy,hx⟩
  exact (analyticAt_id.fun_pow _).fun_mul (h w (mem_univ _))

private theorem scaled_shell (n : ℕ) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : MeasurableSet s) :
    (chiSqLaw (n+1)).real s =
      ∫ t in (fun t : ℝ => a^2*t) ⁻¹' s,
        a^(n+1) * Real.exp ((1-a^2)*t/2) ∂chiSqLaw (n+1) := by
  have hm : Measurable (fun t : ℝ => a^2*t) := by fun_prop
  have h := chi_scale (n+1) ha ((measurable_const (a := (1:ℝ))).indicator hs)
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [h,← integral_indicator (hm hs)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : a^2*t ∈ s
  · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ (fun x => a^2*x) ⁻¹' s from ht), mul_one]
  · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ (fun x => a^2*x) ⁻¹' s from ht),
      mul_zero]

/-- For a positive real semiaxis the scaled integral is exactly the
residual chi-square probability at the squared semiaxis. -/
theorem radialCDF_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    radialCDF n (x:ℂ) = ↑((chiSqLaw (n+1)).real (Iic (x^2))) := by
  have h : (fun t => x^2*t) ⁻¹' Iic (x^2) =ᵐ[chiSqLaw (n+1)] Icc (0:ℝ) 1 := by
    filter_upwards [chiSqLaw_nonneg (n+1)] with t ht
    change x^2*t ≤ x^2 ↔ 0 ≤ t ∧ t ≤ 1
    rw [and_iff_right ht]
    exact (mul_le_iff_le_one_right (by positivity))
  rw [scaled_shell n hx measurableSet_Iic, setIntegral_congr_set h,
    radialCDF, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  simp [Complex.ofReal_exp, mul_div_assoc]

private theorem radial_real_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (radialCDF n (t:ℂ)).re)
      (deriv (radialCDF n) (x:ℂ)).re x :=
  (radialCDF_analytic n _).differentiableAt.hasDerivAt.real_of_complex

private theorem positive_somewhere (n : ℕ) :
    ∃ x : ℝ, 0 < x ∧ 0 < (deriv (radialCDF n) (x:ℂ)).re := by
  have hc := continuous_iff_continuousAt.mpr fun t => (radial_real_deriv n t).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hc.continuousOn
    (fun t _ => radial_real_deriv n t)
  refine ⟨x,hx.1,?_⟩
  rw [he, radialCDF_real _ zero_lt_one, Complex.ofReal_zero, radialCDF_zero]
  simp only [Complex.ofReal_re, Complex.zero_re, sub_zero, div_one, one_pow]
  exact ENNReal.toReal_pos ((chiSqLaw_interval n le_rfl zero_lt_one).trans_le
    (measure_mono (fun _ h => h.2.le))).ne' (measure_ne_top _ _)

private theorem radial_increment (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    (radialCDF n (y:ℂ)).re - (radialCDF n (x:ℂ)).re =
      (chiSqLaw (n+1)).real (Ioc (x^2) (y^2)) := by
  have h := pow_le_pow_left₀ hx.le hy.le 2
  rw [radialCDF_real _ hx,radialCDF_real _ (hx.trans hy), Complex.ofReal_re,
    Complex.ofReal_re,← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, Iic_sdiff_Iic]

private theorem radial_scaled_increment (n : ℕ) {x y a : ℝ}
    (hx : 0 < x) (hy : x < y) (ha : 0 < a) :
    (radialCDF n ↑(a*y)).re - (radialCDF n ↑(a*x)).re =
      ∫ t in Ioc (x^2) (y^2), a^(n+1) * Real.exp ((1-a^2)*t/2) ∂chiSqLaw (n+1) := by
  have h : (fun t => a^2*t) ⁻¹' Ioc ((a*x)^2) ((a*y)^2) = Ioc (x^2) (y^2) := by
    ext t
    simp only [mem_preimage,mem_Ioc,mul_pow,
      mul_le_mul_iff_right₀ (sq_pos_of_pos ha), mul_lt_mul_iff_right₀ (sq_pos_of_pos ha)]
  rw [radial_increment n (mul_pos ha hx) (mul_lt_mul_of_pos_left hy ha),
    scaled_shell n ha measurableSet_Ioc,h]

private theorem scaled_slope_lower (n : ℕ) {x a : ℝ}
    (hx : 0 < x) (ha : 0 < a) {K : ℝ}
    (hK : K < a^(n+1) * Real.exp ((1-a^2)*x^2/2)) :
    K * (deriv (radialCDF n) (x:ℂ)).re ≤
      (deriv (radialCDF n) ↑(a*x)).re * a := by
  let g : ℝ → ℝ := fun t => a^(n+1) * Real.exp ((1-a^2)*t/2)
  have hg : Continuous g := by unfold g; fun_prop
  have hk : {t | K < g t} ∈ 𝓝 (x^2) := (hg.tendsto _).eventually_const_lt hK
  obtain ⟨l,u,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hk
  have ht := (show Continuous (fun t : ℝ => t^2) by fun_prop).tendsto x
  have hd : HasDerivAt (fun t => a*t) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  have h₁ := ((radial_real_deriv n x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).const_mul K
  have h₂ := ((radial_real_deriv n (a*x)).comp x hd).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ht.eventually_lt_const hu.2)] with y hy hy'
  change x < y at hy
  change y^2 < u at hy'
  rw [slope_def_field,slope_def_field,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hy.le)
  simp only [Function.comp_apply,radial_increment n hx hy,radial_scaled_increment n hx hy ha]
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  have hi : IntegrableOn g (Ioc (x^2) (y^2)) (chiSqLaw (n+1)) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact setIntegral_mono_on (integrable_const _).integrableOn hi measurableSet_Ioc
    (fun _ h => (show K < g _ from hs ⟨hu.1.trans h.1,h.2.trans_lt hy'⟩).le)

/-- Appendix B.1. Every positive radius has positive real derivative,
by comparing the mass of a thin shell before and after rescaling. -/
theorem radialCDF_deriv_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (deriv (radialCDF n) (x:ℂ)).re := by
  obtain ⟨y,hy,hd⟩ := positive_somewhere n
  have ha := div_pos hx hy
  have hp : 0 < (x/y)^(n+1) * Real.exp ((1-(x/y)^2)*y^2/2) := by positivity
  obtain ⟨K,hK,hK'⟩ := exists_between hp
  have h := (mul_pos hK hd).trans_le (scaled_slope_lower n hy ha hK')
  rw [div_mul_cancel₀ _ hy.ne'] at h
  exact pos_of_mul_pos_left h ha.le

/-- The complex derivative at positive real radii lies on the real axis. -/
theorem radialCDF_deriv_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (radialCDF n) (x:ℂ) = ↑(deriv (radialCDF n) (x:ℂ)).re := by
  have hd := (radialCDF_analytic n (x:ℂ)).differentiableAt.hasDerivAt.comp_ofReal
  refine hd.unique ((radial_real_deriv n x).ofReal_comp.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [radialCDF_real n ht, Complex.ofReal_re]

end CLRT
