module

public import CLRT.AngularContourPrimitive
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vertical deformation of the angular finite part in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Real
namespace CLRT.Kummer

variable {s l : ℂ} {v z K : ℝ} {f : ℂ → ℂ}

/-- `lem:angular`. Real dilation of the finite part, including the
explicit term restoring the value at zero. -/
theorem finitePart_scale (s : ℂ) (hv : 0 < v) {u : ℝ} (hu : 0 < u) (g : ℂ → ℂ) :
    (u:ℂ)^s * finitePart s v (fun x => g ((u:ℂ)*x)) =
      finitePart s (v*u) (fun x => g x) := by
  let h := fun x : ℝ => (x:ℂ)^(s-1) * (g x - g ↑(0:ℝ))
  have he : (u:ℂ)^s * (∫ x in (0:ℝ)..v,
      (x:ℂ)^(s-1) * (g ((u:ℂ)*x) - g (u*↑(0:ℝ)))) =
      (u:ℂ) * ∫ x in (0:ℝ)..v, h (x*u) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.le]
    intro x hx
    unfold h
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_mul_cpow hx.1,
      mul_comm (x:ℂ) u,Complex.ofReal_zero,mul_zero]
    have hn := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [Complex.cpow_sub _ _ hn,Complex.cpow_one]
    field_simp
  rw [intervalIntegral.integral_comp_mul_right h hu.ne', zero_mul,
      Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀
        (Complex.ofReal_ne_zero.mpr hu.ne')] at he
  unfold finitePart
  rw [mul_add, he, Complex.ofReal_mul, Complex.ofReal_mul_cpow hv.le]
  simp only [h, Complex.ofReal_zero, mul_zero]
  ring

private theorem cpow_bound (hs' : s.re < 0) (hl : 0 < l.re) {a : ℂ}
    (ha : a.re = l.re) :
    ‖a^(s-1)‖ ≤ l.re^(s.re-1) * Real.exp (π * |s.im|) := by
  have hr : l.re ≤ ‖a‖ := ha ▸ Complex.re_le_norm a
  have he : -(a.arg * s.im) ≤ π * |s.im| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi a) (abs_nonneg _)
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
    div_eq_mul_inv,← Real.exp_neg]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hl hr (by linarith))
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (Real.rpow_nonneg hl.le _)

private def vertical (l : ℂ) := closedBall (0:ℂ) ‖l‖ ∩ {a : ℂ | a.re = l.re}

private theorem vertical_convex (l : ℂ) : Convex ℝ (vertical l) :=
  (convex_closedBall _ _).inter (convex_hyperplane Complex.reCLM.toLinearMap.isLinear l.re)

private theorem radial_mem {a : ℂ} (ha : a ∈ vertical l)
    {x : ℝ} (hx : x ∈ Icc 0 v) : a*x ∈ closedBall (0:ℂ) (v*‖l‖) := by
  have hn : ‖a‖ ≤ ‖l‖ := by simpa only [mem_closedBall,dist_zero_right] using ha.1
  rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_of_nonneg hx.1,mul_comm]
  exact mul_le_mul hx.2 hn (norm_nonneg _) (hx.1.trans hx.2)

private theorem contour_bound (hs : -1 < s.re) (hs' : s.re < 0)
    (hv : 0 < v) (hl : 0 < l.re)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 (v*‖l‖)))
    (hb : ∀ a ∈ vertical l, ‖f (a*v)‖ ≤ K) :
    ‖l^s * finitePart s v (fun x => f (l*x)) -
      finitePart s (v*l.re) (fun x => f x)‖ ≤
      (l.re^(s.re-1) * Real.exp (π * |s.im|) * v^s.re * ‖l - (l.re:ℂ)‖) * K := by
  have h₀ : s ≠ 0 := by intro h; simp [h] at hs'
  have hm (a : ℂ) (h : a ∈ vertical l) :=
    finitePart_primitive (g := f) (a := a) hs h₀ hv
      (show 0 < a.re from h.2.symm ▸ hl) (fun _ hx => ha _ (radial_mem h hx))
  have hu : (l.re:ℂ) ∈ vertical l := by
    refine ⟨?_,rfl⟩
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hl.le]
    exact Complex.re_le_norm _
  have h₁ : l ∈ vertical l := ⟨by simp,rfl⟩
  have hn (a : ℂ) (h : a ∈ vertical l) :
      ‖a^(s-1) * (v:ℂ)^s * f (a*v)‖ ≤
        l.re^(s.re-1) * Real.exp (π * |s.im|) * v^s.re * K := by
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (cpow_bound hs' hl h.2)
      (Real.rpow_nonneg hv.le _)) (hb _ h) (norm_nonneg _) (by positivity)
  have he := (vertical_convex l).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hm a ha).hasDerivWithinAt) hn hu h₁
  rw [finitePart_scale s hv hl f, mul_right_comm _ K] at he
  exact he

/-- `lem:angular`. Deforming the ray to the positive real axis leaves
only a vertical segment. The exponential is constant in modulus there.
The bound holds for any real exponent parameter. -/
theorem finitePart_contour (hs : -1 < s.re) (hs' : s.re < 0)
    (hv : 0 < v) (hl : 0 < l.re) (z : ℝ)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 (v*‖l‖)))
    (hb : ∀ x ∈ closedBall (0:ℂ) (v*‖l‖), ‖f x‖ ≤ K) :
    ‖l^s * finitePart s v (fun x => Complex.exp (-(z:ℂ)*l*x) * f (l*x)) -
      finitePart s (v*l.re) (fun x => Complex.exp (-(z:ℂ)*x) * f x)‖ ≤
      (l.re^(s.re-1) * Real.exp (π * |s.im|) * v^s.re * ‖l - (l.re:ℂ)‖) *
        K * Real.exp (-z*v*l.re) := by
  let g := fun x : ℂ => Complex.exp (-(z:ℂ)*x) * f x
  have hg : AnalyticOnNhd ℂ g (closedBall 0 (v*‖l‖)) :=
    fun x hx => (analyticAt_const.mul analyticAt_id).cexp.mul (ha x hx)
  have hm (a : ℂ) (h : a ∈ vertical l) : ‖g (a*v)‖ ≤ K * Real.exp (-z*v*l.re) := by
    have he : (-(z:ℂ)*(a*v)).re = -z*v*l.re := by
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
        Complex.ofReal_im,show a.re = l.re from h.2]
      ring
    unfold g
    rw [norm_mul,Complex.norm_exp,he,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (radial_mem h (right_mem_Icc.mpr hv.le)))
      (Real.exp_pos _).le
  have h := contour_bound hs hs' hv hl hg hm
  simp only [g,← mul_assoc] at h
  exact h

end CLRT.Kummer
