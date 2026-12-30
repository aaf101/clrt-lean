module
import all CLRT.WindowIntegral
public import CLRT.PoleCalibrationMoments
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact tilted complex chi-square moments for the calibration in Appendix C.2. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory Metric
namespace CLRT.Wide

private theorem tilt_zero (k : ℕ) {x : ℝ} (hx : x < 1) :
    (Real.sqrt (1-x))^k * (∫ d, Real.exp (x*(d/2)) ∂chiSqLaw k) = 1 := by
  have ha := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have h := chi_scale k (f := fun _ => 1) ha measurable_const
  have he (d : ℝ) : (1-(Real.sqrt (1-x))^2)*d/2 = x*(d/2) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hx.le)]
    ring
  simpa only [integral_const, probReal_univ, one_smul, he, mul_one, integral_const_mul] using h.symm

private theorem tilt_one (n : ℕ) {x : ℝ} (hx : x < 1) :
    (Real.sqrt (1-x))^(n+1) * (∫ d, Real.exp (x*(d/2)) * d ∂chiSqLaw (n+1)) =
      ((n:ℝ)+1)/(1-x) := by
  have ha := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have h := chi_scale (n+1) (f := fun d => d) ha measurable_id
  have he (d : ℝ) :
      (Real.sqrt (1-x))^(n+1) * Real.exp ((1-(Real.sqrt (1-x))^2)*d/2) *
        ((Real.sqrt (1-x))^2*d) =
      ((Real.sqrt (1-x))^(n+1) * (Real.exp (x*(d/2))*d)) * (1-x) := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hx.le),sub_sub_cancel,mul_div_assoc]
    ring
  simp only [he,Scale.chi_mean,integral_mul_const,integral_const_mul] at h
  exact (eq_div_iff (sub_pos.mpr hx).ne').mpr h.symm

private theorem exp_mem (k : ℕ) {t : ℝ} (ht : t < 1/2) :
    t ∈ interior (integrableExpSet (fun x => x) (chiSqLaw k)) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Iio_mem_nhds ht] with u hu
  change Integrable (fun d => Real.exp (u*d)) (chiSqLaw k)
  by_contra hn
  have h := tilt_zero k (show 2*u < 1 by linarith [show u < 1/2 from hu])
  simp_rw [show ∀ d : ℝ, 2*u*(d/2) = u*d from fun d => by ring] at h
  rw [integral_undef hn,mul_zero] at h
  exact zero_ne_one h

theorem envelope (k m : ℕ) :
    Integrable (fun d : ℝ => Real.exp ((31/32)*(d/2)) * d^m) (chiSqLaw k) := by
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (exp_mem k (by norm_num : (31:ℝ)/64 < 1/2)) m
  apply h.congr
  exact ae_of_all _ (fun d => by dsimp; ring_nf)

private theorem half_re {w : ℂ} (hw : ‖w‖ < 1) : (w/2).re < 1/2 := by
  rw [Complex.div_ofNat_re]
  linarith [Complex.re_le_norm w]

private theorem mass_analytic (n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ => (Complex.sqrt (1-w))^(n+1)) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hc : 1-z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (.inl (by simpa using sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)))
  exact ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hc).comp_of_eq
    (analyticAt_const.fun_sub analyticAt_id) rfl).fun_pow _

private theorem sqrt_real {x : ℝ} (hx : x < 1) :
    Complex.sqrt (1-(x:ℂ)) = ↑(Real.sqrt (1-x)) := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.sqrt_of_nonneg
    (by exact_mod_cast sub_nonneg.mpr hx.le),Complex.ofReal_re]

theorem moment_zero (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    (Complex.sqrt (1-w))^(n+1) *
      (∫ d, Complex.exp (w*((d:ℂ)/2)) ∂chiSqLaw (n+1)) = 1 := by
  let F := complexMGF (fun x => x) (chiSqLaw (n+1))
  have hm : AnalyticOnNhd ℂ (fun w : ℂ => F (w/2)) (ball 0 1) := by
    intro z hz
    exact (analyticAt_complexMGF (exp_mem (n+1) (half_re (mem_ball_zero_iff.mp hz)))).comp
      (f:=fun w : ℂ => w/2) (analyticAt_id.div_const)
  have ht (z : ℂ) : F (z/2) =
      (∫ d, Complex.exp (z*((d:ℂ)/2)) ∂chiSqLaw (n+1)) := by
    unfold F complexMGF
    simp_rw [show ∀ d : ℝ, z/2 * (d:ℂ) = z * ((d:ℂ)/2) from fun d => by ring]
  rw [← ht]
  refine extend_real (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
    ((mass_analytic n).mul hm) (g:=fun _ => 1) (fun _ _ => analyticAt_const) ?_
    (mem_ball_zero_iff.mpr hw)
  intro x hx
  simp only [sqrt_real hx.2,ht]
  have he := congrArg Complex.ofReal (tilt_zero (n+1) hx.2)
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← integral_complex_ofReal,Complex.ofReal_one] at he
  simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat] using he

theorem moment_one (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    (Complex.sqrt (1-w))^(n+1) *
      (∫ d, Complex.exp (w*((d:ℂ)/2)) * (d:ℂ) ∂chiSqLaw (n+1)) =
    ((n:ℂ)+1)/(1-w) := by
  let F := complexMGF (fun x => x) (chiSqLaw (n+1))
  have hm : AnalyticOnNhd ℂ (fun w : ℂ => deriv F (w/2)) (ball 0 1) := by
    intro z hz
    exact (analyticAt_complexMGF (exp_mem (n+1) (half_re (mem_ball_zero_iff.mp hz)))).deriv.comp
      (f:=fun w : ℂ => w/2) analyticAt_id.div_const
  have ht (z : ℂ) (hz : ‖z‖ < 1) : deriv F (z/2) =
      (∫ d, Complex.exp (z*((d:ℂ)/2)) * (d:ℂ) ∂chiSqLaw (n+1)) := by
    rw [show deriv F (z/2) = _ from (hasDerivAt_complexMGF
      (exp_mem (n+1) (half_re hz))).deriv]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only
    rw [show z/2 * (d:ℂ) = z * ((d:ℂ)/2) by ring,mul_comm]
  have hr : AnalyticOnNhd ℂ (fun z : ℂ => ((n:ℂ)+1)/(1-z)) (ball 0 1) := by
    intro z hz
    have hne : 1-z ≠ 0 := by
      intro hh
      rw [← sub_eq_zero.mp hh,mem_ball_zero_iff,norm_one] at hz
      exact lt_irrefl _ hz
    exact analyticAt_const.div (analyticAt_const.fun_sub analyticAt_id) hne
  rw [← ht w hw]
  refine extend_real (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
    ((mass_analytic n).mul hm) hr ?_ (mem_ball_zero_iff.mpr hw)
  intro x hx
  have hx' : ‖(x:ℂ)‖ < 1 := by simpa [abs_of_pos hx.1] using hx.2
  simp only [sqrt_real hx.2,ht x hx']
  have he := congrArg Complex.ofReal (tilt_one n hx.2)
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← integral_complex_ofReal] at he
  simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast] using he

end CLRT.Wide

