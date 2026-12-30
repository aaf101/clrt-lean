module

public import CLRT.ChartTube
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Fourier shift following `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Upper FirstOrder
variable {k n : ℕ}

open scoped FourierTransform RealInnerProductSpace
open Complex (I)
variable {g : (Fin n → ℂ) → ℂ} {A C d B : ℝ}

def window (g : (Fin n → ℂ) → ℂ) (x : Vec n) :=
  g (fun i => (x i:ℂ)) * Complex.exp (-(‖x‖:ℂ)^2)

private def shiftLog (u w : Vec n) (z : ℂ) (x : Vec n) : ℂ :=
  (-(‖x‖:ℂ)^2 - 2*z*↑⟪x,u⟫ - z^2*(‖u‖:ℂ)^2) +
    (-2*(Real.pi:ℂ) * (↑⟪x,w⟫ + z*↑⟪u,w⟫)) * I

private def kernel (g : (Fin n → ℂ) → ℂ) (u w : Vec n) (z : ℂ) (x : Vec n) :=
  g (fun i => (x i:ℂ) + z * (u i:ℂ)) * Complex.exp (shiftLog u w z x)

theorem gauss_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec n => Real.exp (-c * ‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (c:ℂ)) hc 0 (0 : Vec n)).norm
  simpa [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul] using h

private theorem real_part (u w x : Vec n) (z : ℂ) :
    (shiftLog u w z x).re =
      -‖x + z.re • u‖^2 + z.im^2 * ‖u‖^2 + 2 * Real.pi * z.im * ⟪u,w⟫ := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp [shiftLog,sq,Complex.mul_re,Complex.mul_im]
  ring

private theorem real_log (u w x : Vec n) (z : ℝ) :
    shiftLog u w z x = -(‖x + z • u‖:ℂ)^2 +
      ↑(-2*Real.pi * ⟪x+z • u,w⟫) * I := by
  rw [← Complex.ofReal_pow,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inner_add_left,real_inner_smul_left]
  unfold shiftLog
  push_cast
  ring

private theorem kernel_real (g : (Fin n → ℂ) → ℂ) (u w : Vec n) (r : ℝ) :
    ∫ x, kernel g u w r x = 𝓕 (window g) w := by
  rw [Real.fourier_eq']
  conv_rhs => rw [← integral_add_right_eq_self _ (r • u)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [kernel,window,real_log,Complex.exp_add,smul_eq_mul]
  have hs (i : Fin n) : (x i : ℂ) + (r:ℂ)*(u i:ℂ) = ((x+r • u) i : ℂ) := by
    change _ = ((x i+r*u i : ℝ):ℂ)
    push_cast
    rfl
  rw [show (fun i => (x i : ℂ) + (r:ℂ)*(u i:ℂ)) = (fun i => ((x+r • u) i : ℂ)) from funext hs]
  ring

theorem Tube.window_cont (h : Tube g A C d B) : Continuous (window g) :=
  (h.cont.comp (PiLp.continuous_ofLp 2 _)).mul (by fun_prop)

theorem Tube.window_norm (h : Tube g A C d B) (x : Vec n) :
    ‖window g x‖ ≤ A * Real.exp (-‖x‖^2) := by
  have hg := h.growth (fun i => (x i : ℂ)) (by simp [imCol,colSq]; positivity)
  simp only [window,norm_mul,Complex.norm_exp,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (by simpa [imCol,colSq] using hg) (Real.exp_pos _).le

theorem Tube.window_int (h : Tube g A C d B) : Integrable (window g) := by
  have hi : Integrable (fun x : Vec n => Real.exp (-‖x‖^2)) :=
    by simpa using gauss_integrable n zero_lt_one
  exact (hi.const_mul A).mono' h.window_cont.aestronglyMeasurable (ae_of_all _ h.window_norm)

private theorem column_im (u x : Vec n) (z : ℂ) :
    colSq (imCol (fun i => (x i:ℂ) + z*(u i:ℂ))) = z.im^2 * ‖u‖^2 := by
  have he : imCol (fun i => (x i:ℂ) + z*(u i:ℂ)) = z.im • u.ofLp := by
    ext i
    simp [imCol]
  rw [he,colSq_smul,← norm_sq_col]

private theorem Tube.kernel_bound (h : Tube g A C d B) (u w x : Vec n) (z : ℂ)
    (hz : z.im^2 * ‖u‖^2 ≤ (d*B)^2) :
    ‖kernel g u w z x‖ ≤ A * Real.exp ((C+1)*z.im^2*‖u‖^2 + 2*Real.pi*z.im*⟪u,w⟫) *
      Real.exp (-‖x + z.re • u‖^2) := by
  have hm := h.growth (fun i => (x i:ℂ) + z*(u i:ℂ)) (by rwa [column_im])
  rw [column_im] at hm
  rw [kernel,norm_mul,Complex.norm_exp,real_part]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,mul_assoc A (Real.exp _) (Real.exp _),← Real.exp_add]
  congr 2
  ring

private theorem gaussian_ineq (x u : Vec n) (z : ℂ) (hz : ‖z‖ < 2) :
    -‖x + z.re • u‖^2 ≤ 4*‖u‖^2 + -(1/2) * ‖x‖^2 := by
  have hre := (Complex.abs_re_le_norm z).trans hz.le
  have he : ‖x‖ ≤ ‖x + z.re • u‖ + 2*‖u‖ := by
    calc
      _ = ‖x + z.re • u - z.re • u‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + z.re • u‖ + ‖z.re • u‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs]
        gcongr
  have ht := pow_le_pow_left₀ (norm_nonneg _) he 2
  nlinarith [sq_nonneg (‖x + z.re • u‖ - 2*‖u‖)]

private theorem Tube.integrand_analytic (h : Tube g A C d B) (hA : 0 ≤ A)
    (hd : 0 < d) (hB : 0 < B) {u w : Vec n} (hu : 2*‖u‖ ≤ d*B) :
    AnalyticOnNhd ℂ (fun z => ∫ x, kernel g u w z x) (ball 0 2) := by
  apply analytic_integral_on (F := kernel g u w) isOpen_ball
  · intro z
    have hm := h.meas.comp (show Measurable (fun x : Vec n =>
      fun i => (x i:ℂ) + z*(u i:ℂ)) by fun_prop)
    exact (hm.mul (show Measurable (fun x => Complex.exp (shiftLog u w z x)) by
      unfold shiftLog; fun_prop)).aestronglyMeasurable
  · intro x
    have he := h.entire (fun z => fun i => (x i:ℂ) + z*(u i:ℂ)) (by fun_prop)
    exact (he.mul (show Differentiable ℂ (fun z => Complex.exp (shiftLog u w z x)) by
      unfold shiftLog; fun_prop)).differentiableOn
  intro z hz
  let m := fun z : ℂ => A * Real.exp ((C+1)*z.im^2*‖u‖^2 + 2*Real.pi*z.im*⟪u,w⟫)
  have hm : Continuous m := by unfold m; fun_prop
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 2).bddAbove_image hm.continuousOn
  refine ⟨_,(gauss_integrable n (by norm_num : (0:ℝ)<1/2)).const_mul (K*Real.exp (4*‖u‖^2)),
    ball 0 2,isOpen_ball.mem_nhds hz,ae_of_all _ fun x t ht => ?_⟩
  have ht' : ‖t‖ < 2 := by simpa using ht
  have ht₀ := (Complex.abs_im_le_norm t).trans ht'.le
  have ht₁ : t.im^2 * ‖u‖^2 ≤ (d*B)^2 := by
    rw [← mul_pow]
    rw [← sq_abs,← sq_abs (d*B)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_pos (by positivity : 0 < d*B)]
    exact (mul_le_mul_of_nonneg_right ht₀ (norm_nonneg _)).trans hu
  have ht₂ : m t ≤ K := hK (mem_image_of_mem m (ball_subset_closedBall ht))
  refine (h.kernel_bound u w x t ht₁).trans ?_
  rw [mul_assoc K,← Real.exp_add]
  exact mul_le_mul ht₂ (Real.exp_le_exp.mpr (gaussian_ineq x u t ht')) (Real.exp_pos _).le
    ((show 0 ≤ m t by unfold m; positivity).trans ht₂)


/-- `sec:fisher`, after `eq:complex`. Translate the Fourier integral to x − i u.
For real translations this is ordinary invariance of volume. Gaussian domination
on the disk of translations gives the identity at −i by analytic continuation. -/
theorem Tube.shift_bound (h : Tube g A C d B) (hA : 0 ≤ A) (hd : 0 < d) (hB : 0 < B)
    {u : Vec n} (hu : 2*‖u‖ ≤ d*B) (w : Vec n) :
    ‖𝓕 (window g) w‖ ≤ A * Real.exp ((C+1)*‖u‖^2 - 2*Real.pi*⟪u,w⟫) *
      ∫ x : Vec n, Real.exp (-‖x‖^2) := by
  have hm := h.integrand_analytic (w:=w) hA hd hB hu
  have he : (∫ x, kernel g u w (-I) x) = 𝓕 (window g) w := by
    exact hm.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num))
      (real_frequent (kernel_real g u w)) (by simp : -I ∈ ball (0:ℂ) 2)
  have hi : Integrable (fun x : Vec n => Real.exp (-‖x‖^2)) :=
    by simpa using gauss_integrable n zero_lt_one
  rw [← he,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  refine ae_of_all _ fun x => ?_
  have hu' : (-I).im^2 * ‖u‖^2 ≤ (d*B)^2 := by
    simp only [Complex.neg_im,Complex.I_im,neg_sq,one_pow,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg u]) _
  simpa [sub_eq_add_neg] using h.kernel_bound u w x (-I) hu'

end CLRT.Chart
