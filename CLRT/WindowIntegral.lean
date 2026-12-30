module

public import CLRT.SectorReduction

/-!
# A fixed Gaussian integral for the moving calibration window

Appendix C.2, `eq:calibration-large`. Scaling the second semiaxis by
√(1−w) leaves the residual integration law fixed. The real square root
in the first semiaxis is zero beyond the truncation d=A².
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric
namespace CLRT

/-- The rescaled acceptance probability at semiaxes z and A√(1−w). -/
def windowIntegral (n : ℕ) (A : ℝ) (w z : ℂ) : ℂ :=
  (Complex.sqrt (1-w))^(n+1) * ∫ d, Complex.exp (w*((d:ℂ)/2)) *
    radialCDF 0 (z * (Real.sqrt (1-d/A^2):ℂ)) ∂chiSqLaw (n+1)

private theorem radial_residual (n : ℕ) {z : ℝ} (hz : 0 < z) (t : ℝ) :
    radialCDF 0 ((z:ℂ) * (Real.sqrt t:ℂ)) = ↑((chiCalibration n).F (z^2*t)) := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [← Complex.ofReal_mul, radialCDF_real _ (mul_pos hz (Real.sqrt_pos.mpr ht)),
      mul_pow,Real.sq_sqrt ht.le]
    rfl
  · rw [Real.sqrt_eq_zero_of_nonpos ht, Complex.ofReal_zero,mul_zero,radialCDF_zero,
      (chiCalibration n).zero (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) ht),
      Complex.ofReal_zero]

open scoped ComplexOrder in
private theorem real_window_root {w : ℝ} (hw : w < 1) :
    Complex.sqrt (1 - (w:ℂ)) = ↑(Real.sqrt (1-w)) := by
  have h : 0 ≤ 1 - (w:ℂ) := by exact_mod_cast (sub_pos.mpr hw).le
  rw [Complex.sqrt_of_nonneg h,Complex.sub_re,Complex.one_re,Complex.ofReal_re]

private theorem window_real (n : ℕ) {A w z : ℝ} (hA : 0 < A) (hw : w < 1) (hz : 0 < z) :
    windowIntegral n A w z = ellipsoid n (z,(A:ℂ)*Complex.sqrt (1-w)) := by
  let a := Real.sqrt (1-w)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hw)
  have he : a^2 = 1-w := Real.sq_sqrt (sub_pos.mpr hw).le
  have hm : Measurable (fun d : ℝ => (chiCalibration n).F (z^2*(1-d/(A*a)^2))) :=
    (chiCalibration n).continuous.measurable.comp (by fun_prop)
  rw [windowIntegral,real_window_root hw,← Complex.ofReal_mul,
    ellipsoid_real _ _ _ hz (mul_pos hA ha),Calibration.M,chi_scale (n+1) ha hm,
    ← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with d
  have hdiv : a^2*d / (A*a)^2 = d/A^2 := by field_simp
  rw [hdiv,← mul_div_assoc,radial_residual n hz,he,sub_sub_cancel]
  simp [Complex.ofReal_exp, a,mul_assoc]

private def term (A : ℝ) (w z : ℂ) (d : ℝ) : ℂ :=
  Complex.exp (w*((d:ℂ)/2)) * radialCDF 0 (z * (Real.sqrt (1-d/A^2):ℂ))

private theorem term_cont (A : ℝ) (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : ℂ × ℝ => term A (f p.1) (g p.1) p.2) := by
  have hr : Continuous (radialCDF 0) :=
    continuous_iff_continuousAt.mpr fun y => (radialCDF_analytic 0 y).continuousAt
  unfold term
  exact Continuous.mul (by fun_prop) (hr.comp (by fun_prop))

private theorem term_zero {A d : ℝ} (hA : 0 < A) (hd : A^2 ≤ d) (w z : ℂ) :
    term A w z d = 0 := by
  have h : 1 - d/A^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity)).mpr hd)
  simp [term,Real.sqrt_eq_zero_of_nonpos h]

private theorem term_integral_analytic (n : ℕ) {A : ℝ} (hA : 0 < A)
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (y : ℂ) :
    AnalyticAt ℂ (fun v => ∫ d, term A (f v) (g v) d ∂chiSqLaw (n+1)) y := by
  have hc := term_cont A f g hf.continuous hg.continuous
  have h : AnalyticOnNhd ℂ (fun v => ∫ d, term A (f v) (g v) d ∂chiSqLaw (n+1)) univ := by
    apply analytic_integral_on isOpen_univ
    · intro v
      exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro d
      have hr : Differentiable ℂ (radialCDF 0) :=
        fun z => (radialCDF_analytic 0 z).differentiableAt
      unfold term
      exact (Differentiable.mul (by fun_prop) (hr.comp (by fun_prop))).differentiableOn
    · intro v _
      obtain ⟨C,hC⟩ := ((isCompact_closedBall v 1).prod
        (isCompact_Icc (a := (0:ℝ)) (b := A^2))).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨fun _ => |C|,integrable_const _,closedBall v 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
      filter_upwards [chiSqLaw_nonneg _] with d hd
      intro t ht
      rcases le_total d (A^2) with hv | hv
      · exact (hC (t,d) ⟨ht,hd,hv⟩).trans (le_abs_self _)
      · rw [term_zero hA hv,norm_zero]
        exact abs_nonneg _
  exact h y (mem_univ _)

private theorem extend_real {D : Set ℂ} (hD : IsPreconnected D) (h₀ : 0 ∈ D)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hg : AnalyticOnNhd ℂ g D)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, f x = g x) : EqOn f g D := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hD h₀
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with x hx hx'
  exact he x ⟨hx,hx'⟩

private theorem window_real_complex (n : ℕ) {A w : ℝ} (hA : 0 < A) (hw : w < 1) (z : ℂ) :
    windowIntegral n A w z = ellipsoid n (z,(A:ℂ)*Complex.sqrt (1-w)) := by
  have hf : AnalyticOnNhd ℂ (windowIntegral n A w) univ := fun y _ =>
    analyticAt_const.fun_mul
      (term_integral_analytic n hA (differentiable_const (w:ℂ)) differentiable_id y)
  have hg : AnalyticOnNhd ℂ (fun v => ellipsoid n (v,(A:ℂ)*Complex.sqrt (1-w))) univ :=
    fun y _ => (ellipsoid_analytic n _).comp (analyticAt_id.prod analyticAt_const)
  exact extend_real isPreconnected_univ (mem_univ _) hf hg
    (fun _ hx => window_real n hA hw hx.1) (mem_univ z)

/-- Appendix C.2. Inverting the Gaussian scaling in the second coordinate
gives this representation on the entire open unit disk in w. The identity
theorem applies first in z, then in w. -/
theorem windowIntegral_eq_unit (n : ℕ) {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : ‖w‖ < 1)
    (z : ℂ) :
    windowIntegral n A w z = ellipsoid n (z,(A:ℂ)*Complex.sqrt (1-w)) := by
  have hs : AnalyticOnNhd ℂ (fun v : ℂ => Complex.sqrt (1-v)) (ball 0 1) := by
    intro y hy
    rw [mem_ball,dist_zero_right] at hy
    have hc : 1-y ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm y).trans_lt hy)))
    exact (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hc).comp_of_eq
      (analyticAt_const.fun_sub analyticAt_id) rfl
  have hf : AnalyticOnNhd ℂ (fun v => windowIntegral n A v z) (ball 0 1) := fun y hy =>
    ((hs y hy).fun_pow _).fun_mul
      (term_integral_analytic n hA differentiable_id (differentiable_const z) y)
  have hg : AnalyticOnNhd ℂ (fun v => ellipsoid n (z,(A:ℂ)*Complex.sqrt (1-v))) (ball 0 1) :=
    fun y hy => (ellipsoid_analytic n _).comp
      (analyticAt_const.prod (analyticAt_const.fun_mul (hs y hy)))
  exact extend_real (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf hg
    (fun _ hx => window_real_complex n hA hx.2 z) (mem_ball_zero_iff.mpr hw)

theorem windowIntegral_eq (n : ℕ) {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : ‖w‖ < 1/2)
    (z : ℂ) :
    windowIntegral n A w z = ellipsoid n (z,(A:ℂ)*Complex.sqrt (1-w)) :=
  windowIntegral_eq_unit n hA (hw.trans (by norm_num)) z

end CLRT
