module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth estimates for the analytic kernels

For `lem:singularity`, apply Grönwall along each radius of a complex
disk. Along the real axis use the positive real part and an integrating
factor to obtain growth in the opposite direction.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CLRT.Singularity

private theorem radial_point {x z : ℂ} {r t : ℝ} (hz : z ∈ closedBall x r)
    (ht : t ∈ Icc (0:ℝ) 1) : x + (t:ℂ)*(z-x) ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
    (by simpa only [mem_closedBall,dist_eq_norm] using hz)

/-- `lem:singularity`. The log-derivative equation gives a common
upper bound on a complex disk by Grönwall along line segments. -/
theorem complex_growth {F h : ℂ → ℂ} {P M r : ℝ} {x : ℂ}
    (hp : 0 < P) (hM : 0 < M) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ F (closedBall x r))
    (hd : ∀ z ∈ closedBall x r, deriv F z = P * (h z * F z))
    (hb : ∀ z ∈ closedBall x r, ‖h z‖ ≤ M) (z : ℂ) (hz : z ∈ closedBall x r) :
    ‖F z‖ ≤ ‖F x‖ * Real.exp (P*M*r) := by
  let p := fun t : ℝ => x + (t:ℂ)*(z-x)
  let g := fun t : ℝ => F (p t)
  let g' := fun t : ℝ => deriv F (p t) * (z-x)
  have hdz : ‖z-x‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' t) t := by
    have hl : HasDerivAt (fun w : ℂ => x + w*(z-x)) (z-x) (t:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const (z-x)).const_add x)
    exact ((ha (p t) (radial_point hz ht)).differentiableAt.hasDerivAt.comp (t:ℂ) hl).comp_ofReal
  have hc : ContinuousOn g (Icc (0:ℝ) 1) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖g' t‖ ≤ P*M*r * ‖g t‖ + 0 := by
    have ht' : p t ∈ closedBall x r := radial_point hz (Ico_subset_Icc_self ht)
    rw [add_zero]
    unfold g' g
    rw [hd _ ht',norm_mul,norm_mul,norm_mul,Complex.norm_of_nonneg hp.le]
    calc
      _ ≤ P * (‖h (p t)‖ * ‖F (p t)‖) * r :=
        mul_le_mul_of_nonneg_left hdz (by positivity)
      _ ≤ P * (M * ‖F (p t)‖) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul (hb _ ht') le_rfl (norm_nonneg _) hM.le) hp.le) hr.le
      _ = _ := by ring
  have h₀ : g 0 = F x := by simp [g,p]
  have h₁ : g 1 = F z := by simp [g,p]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (congrArg norm h₀).le he 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [gronwallBound_ε0,h₁,sub_zero,mul_one] using hG

private theorem real_derivative {F h : ℂ → ℂ} {P t y b : ℝ}
    (ha : AnalyticAt ℂ F (t:ℂ)) (hr : (F t).im = 0)
    (hd : deriv F t = P * (h t * F t)) :
    HasDerivAt (fun s : ℝ => (F s).re * Real.exp (P*b*(y-s)))
      (P * ((h t).re-b) * (F t).re * Real.exp (P*b*(y-t))) t := by
  have hf := ha.differentiableAt.hasDerivAt.real_of_complex
  have hg := (((hasDerivAt_id' t).const_sub y).const_mul (P*b)).exp
  have hh := hf.mul hg
  rw [hd,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    Complex.mul_re,hr,mul_zero,sub_zero] at hh
  convert hh using 1
  ring

/-- `lem:singularity`. A real lower bound on the logarithmic derivative
gives a growth factor on the positive real branch. -/
theorem real_growth {F h : ℂ → ℂ} {P b x y : ℝ} (hp : 0 < P) (hxy : x ≤ y)
    (ha : ∀ t ∈ Icc x y, AnalyticAt ℂ F (t:ℂ))
    (hr : ∀ t ∈ Icc x y, (F t).im = 0 ∧ 0 < (F t).re)
    (hd : ∀ t ∈ Icc x y, deriv F t = P * (h t * F t))
    (hb : ∀ t ∈ Icc x y, b ≤ (h t).re) :
    ‖F x‖ * Real.exp (P*b*(y-x)) ≤ ‖F y‖ := by
  let g := fun t : ℝ => (F t).re * Real.exp (P*b*(y-t))
  have hg (t : ℝ) (ht : t ∈ Icc x y) :=
    real_derivative (y := y) (b := b) (ha t ht) (hr t ht).1 (hd t ht)
  have hdiff : DifferentiableOn ℝ g (Icc x y) :=
    fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn g (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hdiff.continuousOn
      (hdiff.mono interior_subset)
    intro t ht
    have ht' := interior_subset ht
    rw [show deriv g t = _ from (hg t ht').deriv]
    exact mul_nonneg (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (hb t ht')))
      (hr t ht').2.le) (Real.exp_pos _).le
  have he (t : ℝ) (ht : t ∈ Icc x y) : ‖F t‖ = (F t).re := by
    have hF : F t = ((F t).re:ℂ) := Complex.ext rfl (hr t ht).1
    exact (congrArg norm hF).trans (Complex.norm_of_nonneg (hr t ht).2.le)
  have hx := left_mem_Icc.mpr hxy
  have hy := right_mem_Icc.mpr hxy
  rw [he x hx,he y hy]
  simpa only [g,sub_self,mul_zero,Real.exp_zero,mul_one] using hm hx hy hxy

end CLRT.Singularity
