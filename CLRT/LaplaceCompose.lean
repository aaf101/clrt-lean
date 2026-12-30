module

public import CLRT.LaplaceComposeSeries
public import CLRT.VolterraKernel
public import CLRT.AngularDensityGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The effect of the calibration correction on analytic kernels

The truncated Laplace product estimate controls the Taylor series.
A Cauchy estimate controls the small error in the argument. For the
Kummer functions the resulting constant grows at most exponentially
in the square root of the row index.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CLRT.Laplace
open Volterra Singularity Kummer

variable {d t ρ K N A : ℝ} {c δ : ℂ} {f g : ℂ → ℂ}

private theorem argument_change {w : ℂ}
    (hρ : 0 < ρ) (ha : AnalyticOnNhd ℂ g (closedBall c ρ))
    (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N)
    (hδ : ‖δ‖ ≤ ρ/4) (hw : ‖w‖ ≤ ρ/4) :
    ‖g (c+δ) - g (c+w)‖ ≤ N/(ρ/2) * ‖δ-w‖ := by
  have hsub : closedBall c (ρ/4) ⊆ closedBall c ρ := closedBall_subset_closedBall (by linarith)
  have hbound (z : ℂ) (hz : z ∈ closedBall c (ρ/4)) : ‖deriv g z‖ ≤ N/(ρ/2) := by
    have hs : closedBall z (ρ/2) ⊆ closedBall c ρ := by
      rw [mem_closedBall] at hz
      exact closedBall_subset_closedBall' (by linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ)
      (ha.differentiableOn.diffContOnCl_ball hs) (fun _ h => hb _ (hs (sphere_subset_closedBall h)))
  have hz (a : ℂ) (h : ‖a‖ ≤ ρ/4) : c+a ∈ closedBall c (ρ/4) := by
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha x (hsub hx)).differentiableAt) hbound
    (convex_closedBall c _) (hz _ hw) (hz _ hδ)
  rwa [add_sub_add_left_eq_sub] at h

/-- `lem:flat`. The error factor depends only on the calibration
bounds, the integration length and the Cauchy radius. -/
def composeBound (d ρ K A : ℝ) : ℝ :=
  A/(ρ/2) + (∑' j, E d ρ K j / ρ^j) / ρ

theorem composeBound_nonneg (hd : 0 < d) (hρ : 0 < ρ) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    0 ≤ composeBound d ρ K A := by
  have hs : 0 ≤ ∑' j, E d ρ K j / ρ^j :=
    tsum_nonneg (fun j => div_nonneg (E_nonneg hd hρ hK j) (pow_nonneg hρ.le j))
  exact add_nonneg (div_nonneg hA (half_pos hρ).le) (div_nonneg hs hρ.le)

/-- `lem:flat`. The truncated Laplace expansion survives composition
with an analytic function on any common disk. -/
theorem compose_error (hd : 0 < d) (ht : 0 ≤ t) (hρ : 0 < ρ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (ha : AnalyticOnNhd ℂ g (closedBall c ρ)) (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N)
    (hδ : ‖δ‖ ≤ ρ/4) (hs : ‖LT t d f‖ ≤ ρ/4)
    (he : ‖δ - LT t d f‖ ≤ A * Real.exp (-t*d)) :
    ‖g (c+δ) - g c - LT t d (kernel f (coeff g c))‖ ≤
      composeBound d ρ K A * N * Real.exp (-t*d) := by
  have h₁ := (argument_change hρ ha hb hδ hs).trans
    (mul_le_mul_of_nonneg_left he (div_nonneg hN (half_pos hρ).le))
  have h₂ := LT_exact hd ht hρ hK hN hc hf ha hb hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g (c + LT t d f) - g c) _).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold composeBound
  ring

/-- `lem:flat`. The moving-cutoff error in the Kummer rows, uniformly
over all bounded s, l and c and all nonnegative indices. The use of
the same finite interval in both transforms avoids a further tail. -/
theorem kernel_M_error (hd : 0 < d) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {δ : ℂ}, 0 ≤ t → ‖δ‖ ≤ 1/4 →
      ‖LT t d f‖ ≤ 1/4 → ‖δ - LT t d f‖ ≤ A*Real.exp (-t*d) →
      ∀ s l c : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S → ∀ m : ℕ,
      ‖M (s+m) (l*(c+δ)/2) - M (s+m) (l*c/2) - LT t d (kernel_M f s l c m)‖ ≤
        C * Real.exp (C * Real.sqrt (m+1)) * Real.exp (-t*d) := by
  obtain ⟨D,hD,hu⟩ := M_upper hS (show 0 ≤ S+1 by positivity)
  let C := D + composeBound d 1 K A * D
  have hDC : D ≤ C := le_add_of_nonneg_right
    (mul_nonneg (composeBound_nonneg hd zero_lt_one hK hA) hD.le)
  have hC := hD.trans_le hDC
  refine ⟨C,hC,?_⟩
  intro t δ ht hδ hs he s l c h₁ h₂ h₃ m
  let g (z : ℂ) := M (s+m) (l*z/2)
  have ha : AnalyticOnNhd ℂ g (closedBall c 1) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have hb (z : ℂ) (hz : z ∈ closedBall c 1) :
      ‖g z‖ ≤ D * Real.exp (D * Real.sqrt (m+1)) := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hu _ _ h₁ (argument_norm hS h₂ (by linarith [norm_sub_norm_le z c])) m
  refine (compose_error hd ht zero_lt_one hK (by positivity) hc hf ha hb hδ hs he).trans ?_
  rw [← mul_assoc (composeBound _ _ _ _) D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_left hD.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDC (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le hC.le) (Real.exp_pos _).le

end CLRT.Laplace
