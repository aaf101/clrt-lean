module

public import CLRT.WindowIntegral
public import CLRT.ChiExp

/-!
# Limit in the moving calibration window

Appendix C.2, `eq:calibration-large`. Joint sequential convergence allows
the second semiaxis to escape, the angular parameter to approach zero,
and the first semiaxis to vary in the complex plane simultaneously.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric

namespace CLRT

variable {A : ℕ → ℝ} {w z : ℕ → ℂ} {u : ℂ}

private theorem radial_continuous : Continuous (radialCDF 0) :=
  continuous_iff_continuousAt.mpr fun x => (radialCDF_analytic 0 x).continuousAt

private theorem window_majorant {w z : ℂ} {d R K : ℝ} (A : ℝ) (hd : 0 ≤ d)
    (hw : ‖w‖ ≤ 1/2) (hz : ‖z‖ ≤ R)
    (hK : ∀ x ∈ closedBall (0:ℂ) R, ‖radialCDF 0 x‖ ≤ K) :
    ‖Complex.exp (w*((d:ℂ)/2)) * radialCDF 0 (z * (Real.sqrt (1-d/A^2):ℂ))‖ ≤
      Real.exp (d/4) * K := by
  have he : ‖Complex.exp (w*((d:ℂ)/2))‖ ≤ Real.exp (d/4) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ d/2)).trans_eq (by ring)
  rw [norm_mul]
  refine mul_le_mul he (hK _ (mem_closedBall_zero_iff.mpr ?_)) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.mpr
    (sub_le_self _ (div_nonneg hd (sq_nonneg _))))).trans hz

private theorem window_pointwise (hA : Tendsto A atTop atTop)
    (hw : Tendsto w atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 u)) (d : ℝ) :
    Tendsto (fun j => Complex.exp (w j*((d:ℂ)/2)) *
      radialCDF 0 (z j * (Real.sqrt (1-d/A j^2):ℂ))) atTop (𝓝 (radialCDF 0 u)) := by
  have ha : Tendsto (fun j => A j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hA
  have hs : Tendsto (fun j => (Real.sqrt (1-d/A j^2):ℂ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.div_atTop ha : Tendsto
      (fun j => d / A j ^ 2) atTop (𝓝 0)).const_sub 1).sqrt.ofReal
  have he : Tendsto (fun j => Complex.exp (w j*((d:ℂ)/2))) atTop (𝓝 1) := by
    simpa using (hw.mul_const ((d:ℂ)/2)).cexp
  simpa only [one_mul, mul_one, Function.comp_apply] using
    he.mul ((radial_continuous.tendsto _).comp (hz.mul hs))

private theorem window_average (n : ℕ) (hA : Tendsto A atTop atTop)
    (hw : Tendsto w atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 u)) :
    Tendsto (fun j => ∫ d, Complex.exp (w j*((d:ℂ)/2)) *
      radialCDF 0 (z j * (Real.sqrt (1-d/A j^2):ℂ)) ∂chiSqLaw (n+1))
      atTop (𝓝 (radialCDF 0 u)) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) (‖u‖+1)).exists_bound_of_continuousOn
    radial_continuous.continuousOn
  have he : (∫ _ : ℝ, radialCDF 0 u ∂chiSqLaw (n+1)) = radialCDF 0 u := by simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun d => Real.exp (d/4)*K) ?_ ?_ ((chi_exp_integrable (n+1)).mul_const K)
    (ae_of_all _ (window_pointwise hA hw hz))
  · refine Eventually.of_forall fun j => Continuous.aestronglyMeasurable ?_
    have := radial_continuous
    fun_prop
  filter_upwards [hw.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1/2)),
    hz.norm.eventually (gt_mem_nhds (by linarith : ‖u‖ < ‖u‖+1))] with j hw' hz'
  exact (chiSqLaw_nonneg _).mono fun d hd => window_majorant (A j) hd hw'.le hz'.le hK

/-- `eq:calibration-large`. The moving complex calibration integral
converges jointly to the first-axis probability as A tends to infinity,
w tends to zero and z tends to u. -/
theorem windowIntegral_limit (n : ℕ) {A : ℕ → ℝ} {w z : ℕ → ℂ} {u : ℂ}
    (hA : Tendsto A atTop atTop) (hw : Tendsto w atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 u)) :
    Tendsto (fun j => windowIntegral n (A j) (w j) (z j)) atTop (𝓝 (radialCDF 0 u)) := by
  have h : Tendsto (fun j => 1 - w j) atTop (𝓝 1) := by simpa using hw.const_sub 1
  have hs := ((Complex.continuousAt_sqrt (z := 1) (.inl (by simp))).tendsto.comp h).pow (n+1)
  simpa only [windowIntegral, Complex.sqrt_one, one_pow, one_mul, Function.comp_apply] using
    hs.mul (window_average n hA hw hz)

end CLRT
