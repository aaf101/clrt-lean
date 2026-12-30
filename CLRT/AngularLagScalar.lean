module

public import CLRT.AngularLagContinuity
public import CLRT.LaplaceComposeCalibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Kummer estimates at every lag

A fixed unit disk about the limiting cutoff controls all Taylor
coefficients. The convolution estimates on a larger lag disk then
give the same square-root exponential growth for the moving kernel.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology CLRT.Kummer
namespace CLRT.Volterra

variable {α d S A D R : ℝ} {s l c : ℂ} {F : ℂ → ℂ}

private theorem lag_kernel_bound (hA : 0 ≤ A) (hD : 0 < D)
    (hf : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A) (hd : d < R) (m : ℕ)
    (hb : ∀ z ∈ closedBall c 1, ‖M (s+m) (l*z/2)‖ ≤ D * Real.exp (D*Real.sqrt (m+1)))
    (r : ℝ) (hr : r ∈ Icc 0 d) :
    ‖kernel_M F s l c m r‖ ≤
      A * D * Real.exp (A*d) * Real.exp (D*Real.sqrt (m+1)) := by
  have ha : AnalyticOnNhd ℂ (fun z => M (s+m) (l*z/2)) (closedBall c 1) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have ht (j : ℕ) : ‖taylorM s l c m j‖ ≤ D * 1^j * Real.exp (D*Real.sqrt (m+1)) := by
    simpa only [one_pow,mul_one,div_one,Singularity.coeff,taylorM] using
      Singularity.coeff_bound zero_lt_one ha hb j
  have hz : (r:ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hr.1]
    exact hr.2.trans_lt hd
  have h := kernel_bound hA hD.le zero_le_one (Real.exp_pos _).le hf ht hz
  rw [mul_one,one_mul,Complex.norm_of_nonneg hr.1] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hA)) (by positivity)).trans_eq ?_)
  ring

private theorem lift_rate {X Y Z : ℝ} (hx : 0 ≤ X) (h₁ : X ≤ Z) (h₂ : Y ≤ Z) (m : ℕ) :
    X * Real.exp (Y*Real.sqrt (m+1)) ≤ Z * Real.exp (Z*Real.sqrt (m+1)) :=
  mul_le_mul h₁ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂
    (Real.sqrt_nonneg _))) (Real.exp_pos _).le (hx.trans h₁)

/-- `lem:flat`. The critical-value kernel, its lag correction and the
remainder after calibration share a single square-root exponential
bound, simultaneously over all indices and all admissible lag values. -/
theorem lag_scalar (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hd : d ∈ Ioo (0:ℝ) 1) (hS : 0 < S) :
    let c := zStar hα^2
    let F := Laplace.C₀ n hα
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ q : ℝ in atTop, ∀ s l : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S →
      ∀ m : ℕ,
      ‖M (s+m) (l*knownCritical n α q/2)‖ ≤ H*Real.exp (H*Real.sqrt (m+1)) ∧
      (∀ r ∈ Icc (0:ℝ) d,
        ‖kernel_M F s l c m r‖ ≤ H*Real.exp (H*Real.sqrt (m+1))) ∧
      ‖M (s+m) (l*knownCritical n α q/2) - M (s+m) (l*c/2) -
          Laplace.LT (q/2) d (kernel_M F s l c m)‖ ≤
        H*Real.exp (H*Real.sqrt (m+1)) * Real.exp (-q*d/2) := by
  intro c F
  obtain ⟨R,A,hR,hA,_,hf⟩ := lag_disk hd.2 (Laplace.lemma_cal n hα).1
  obtain ⟨C,hC,hcal⟩ := Laplace.calibration_kernel n hα hd S hS.le
  let T := max S ‖(c:ℂ)‖
  have ht : 0 ≤ T := hS.le.trans (le_max_left _ _)
  obtain ⟨D,hD,hb⟩ := M_upper hS.le (show 0 ≤ T+1 by positivity)
  let H := max D (max C (A*D*Real.exp (A*d)))
  have hd' : D ≤ H := le_max_left _ _
  have hc' : C ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have ha' : A*D*Real.exp (A*d) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hcut : Tendsto (fun q => (knownCritical n α q:ℂ)) atTop (𝓝 (c:ℂ)) :=
    (Complex.continuous_ofReal.tendsto c).comp (FirstOrder.cutoff_limit (n+1) hα)
  refine ⟨H,hD.trans_le hd',?_⟩
  filter_upwards [hcal,hcut.eventually (closedBall_mem_nhds _ zero_lt_one)] with q hq hc
  intro s l hs hl m
  have hM (z : ℂ) (hz : z ∈ closedBall (c:ℂ) 1) :
      ‖M (s+m) (l*z/2)‖ ≤ D * Real.exp (D*Real.sqrt (m+1)) := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hcz : ‖z‖ ≤ T+1 := by
      have hcT : ‖(c:ℂ)‖ ≤ T := le_max_right _ _
      linarith [norm_sub_norm_le z (c:ℂ)]
    exact hb _ _ hs (argument_norm ht (hl.trans (le_max_left _ _)) hcz) m
  refine ⟨(hM _ hc).trans (lift_rate hD.le hd' hd' m),?_,?_⟩
  · exact fun r hr => (lag_kernel_bound hA hD hf hR m hM r hr).trans
      (lift_rate (by positivity) ha' hd' m)
  · rw [show -q*d/2 = -(q/2)*d by ring]
    exact (hq s l hs hl m).trans
      (mul_le_mul_of_nonneg_right (lift_rate hC.le hc' hc' m) (Real.exp_pos _).le)

end CLRT.Volterra
