module

public import CLRT.LaplaceProduct
public import CLRT.LaplaceDensityTransform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform transform and coefficient bounds for the calibration remainder

A bounded segment kernel has Laplace transform bounded by K/t.
The same Cauchy radius may thus be used in every power for large t.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology MeasureTheory
namespace CLRT.Laplace

variable {t d K : ℝ} {f : ℂ → ℂ}

/-- `lem:cal`. The finite transform of a kernel bounded by K is at
most K/t in norm. -/
theorem LT_bound (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K) : ‖LT t d f‖ ≤ K/t := by
  have hi : IntervalIntegrable (fun x => Real.exp (-t*x)) volume 0 d :=
    (show Continuous (fun x => Real.exp (-t*x)) by fun_prop).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hd
    (ae_of_all _ (fun x hx => ?_)) (hi.mul_const K)).trans ?_
  · rw [norm_mul,Complex.norm_exp,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (hf x (Ioc_subset_Icc_self hx)) (Real.exp_pos _).le
  · rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ht.ne'),
      integral_exp,mul_zero,Real.exp_zero,smul_eq_mul,inv_neg,neg_mul,neg_mul_eq_mul_neg,
      neg_sub]
    calc
      _ ≤ t⁻¹ * 1 * K := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
            (inv_nonneg.mpr ht.le)) hK
      _ = _ := by rw [mul_one,div_eq_inv_mul]

variable {F G : ℂ → ℂ} {B : ℂ → ℂ → ℂ} {ρ R : ℝ}

/-- `lem:cal`. A common bound for the kernels on the segment and
eventual smallness of their transforms, uniformly over the whole disk. -/
theorem Regular.uniform_LT (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    (hd : d ∈ Ioo (0:ℝ) 1) (hρ : 0 < ρ) (hr : ρ < R) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ w ∈ closedBall (0:ℂ) ρ, ∀ x ∈ Icc (0:ℝ) d, ‖B w x‖ ≤ K) ∧
      ∀ᶠ t : ℝ in atTop, ∀ w ∈ closedBall (0:ℂ) ρ, ‖LT t d (B w)‖ ≤ ρ/4 := by
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    ).exists_bound_of_continuousOn (hB.continuous.mono (Set.prod_mono
      (closedBall_subset_ball hr) (closedBall_subset_ball hd.2)))
  have hseg (w : ℂ) (hw : w ∈ closedBall (0:ℂ) ρ) (x : ℝ) (hx : x ∈ Icc 0 d) :
      ‖B w x‖ ≤ K := hK (w,x) ⟨hw,by
        rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.1]
        exact hx.2⟩
  have hk := (norm_nonneg _).trans (hseg 0 (mem_closedBall_self hρ.le) 0 ⟨le_rfl,hd.1.le⟩)
  refine ⟨K,hk,hseg,?_⟩
  have hs : Tendsto (fun t : ℝ => K/t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  filter_upwards [eventually_gt_atTop 0,hs.eventually (gt_mem_nhds
    (show 0 < ρ/4 by positivity))] with t ht hsmall
  exact fun w hw => (LT_bound hd.1.le ht hk (hseg w hw)).trans hsmall.le

private theorem coeff_diff {C : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 ρ)) (hg : AnalyticOnNhd ℂ G (closedBall 0 ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖F z - G z‖ ≤ C) (j : ℕ) :
    ‖Singularity.coeff F 0 j / ((j:ℂ)+1) - Singularity.coeff G 0 j / ((j:ℂ)+1)‖ ≤
      C / ρ^j := by
  have h := Singularity.coeff_bound hρ (hf.sub hg) hb j
  have h0 : (0:ℂ) ∈ closedBall 0 ρ := mem_closedBall_self hρ.le
  have hsub : Singularity.coeff F 0 j - Singularity.coeff G 0 j =
      Singularity.coeff (F-G) 0 j := by
    rw [Singularity.coeff,Singularity.coeff,Singularity.coeff,
      iteratedDeriv_sub (hf _ h0).contDiffAt (hg _ h0).contDiffAt,sub_div]
  have he : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)
  rw [← sub_div,hsub,norm_div,he]
  exact (div_le_self (norm_nonneg _) (by simp)).trans h

/-- `lem:cal`. The error of one Lagrange coefficient, including its
division by the order, is controlled by the same summable sequence. -/
theorem LT_product_coeff (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    (hd : d ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (hρ : 0 < ρ) (hr : ρ < R) (hK : 0 ≤ K)
    (hb : ∀ w ∈ closedBall (0:ℂ) ρ, ∀ x ∈ Icc (0:ℝ) d, ‖B w x‖ ≤ K)
    (hs : ∀ w ∈ closedBall (0:ℂ) ρ, ‖LT t d (B w)‖ ≤ ρ/4) (j : ℕ) :
    ‖Singularity.coeff (fun w => LT t d (B w) ^ (j+1)) 0 j / ((j:ℂ)+1) -
      Singularity.coeff (fun w => LT t d (Volterra.conv (B w) (j+1))) 0 j / ((j:ℂ)+1)‖ ≤
      E d ρ K j / ρ^j * Real.exp (-t*d) := by
  rw [div_mul_eq_mul_div,mul_comm (E _ _ _ _)]
  have hsub := closedBall_subset_ball (x := (0:ℂ)) hr
  refine coeff_diff hρ (((hB.analytic_LT t hd).mono hsub).pow _)
    (((hB.conv j).analytic_LT t hd).mono hsub) ?_ j
  intro w hw
  have hc : ContinuousOn (fun x : ℝ => B w x) (Icc 0 d) :=
    (hB.right _ (hsub hw)).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => by
        rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
        exact hx.2.trans_lt hd.2)
  exact LT_product hd.1 ht hρ hK hc (hb w hw) (hs w hw) j

end CLRT.Laplace
