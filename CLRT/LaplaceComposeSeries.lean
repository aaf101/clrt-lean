module

public import CLRT.LaplaceProduct
public import CLRT.SingularitySeries
public import CLRT.VolterraKernelSeries
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the calibration kernel series

The Cauchy estimate for a Taylor coefficient and the convolution
bound on a segment give a summable majorant, allowing termwise
application of the truncated Laplace transform.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
namespace CLRT.Laplace
open Volterra Singularity

variable {d t ρ K N : ℝ} {c : ℂ} {f g : ℂ → ℂ}

private theorem term_bound (hρ : 0 < ρ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (ha : AnalyticOnNhd ℂ g (closedBall c ρ)) (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    ‖coeff g c (j+1) * conv f (j+1) x‖ ≤
      N/ρ * (K * Real.exp (K*d/(ρ/2))) * (1/2)^j := by
  rw [norm_mul]
  refine (mul_le_mul (coeff_bound hρ ha hb (j+1))
    (conv_geometric hK hf (half_pos hρ) j x hx) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ',div_mul_eq_div_div,div_mul_eq_mul_div,← mul_assoc,
    mul_div_assoc _ ((ρ/2)^j),← div_pow,div_right_comm ρ 2 ρ,div_self hρ.ne']

/-- `lem:flat`. Truncated transforms preserve series with a common
summable majorant on the integration segment. -/
theorem LT_hasSum {F : ℕ → ℂ → ℂ} {u : ℕ → ℝ} (t : ℝ) (hd : 0 ≤ d)
    (hu : Summable u)
    (hb : ∀ j : ℕ, ∀ x ∈ Icc (0:ℝ) d, ‖F j x‖ ≤ u j)
    (hf : ∀ j : ℕ, ContinuousOn (fun x : ℝ => F j x) (Icc 0 d)) :
    HasSum (fun j => LT t d (F j)) (LT t d (fun x => ∑' j, F j x)) := by
  let W (x : ℝ) := Complex.exp (-(t:ℂ)*x)
  have hc : Continuous W := by unfold W; fun_prop
  simp only [LT,intervalIntegral.integral_of_le hd]
  apply hasSum_integral_of_dominated_convergence (fun j x => ‖W x‖ * u j)
  · intro j
    exact ((hc.continuousOn.mul (hf j)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j x (Ioc_subset_Icc_self hx)) (norm_nonneg _)
  · exact ae_of_all _ (fun _ => hu.mul_left _)
  · simp_rw [tsum_mul_left]
    exact (hc.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (Summable.of_norm_bounded hu
      (fun j => hb j x (Ioc_subset_Icc_self hx))).hasSum.mul_left _

/-- `lem:flat`. Integrate the analytic kernel assembled from the
Taylor coefficients at c and the convolution powers of f. -/
theorem LT_kernel (t : ℝ) (hd : 0 ≤ d) (hρ : 0 < ρ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (ha : AnalyticOnNhd ℂ g (closedBall c ρ)) (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N) :
    HasSum (fun j : ℕ => coeff g c (j+1) * LT t d (conv f (j+1)))
      (LT t d (kernel f (coeff g c))) := by
  have hu := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hs := LT_hasSum (F := fun j x => coeff g c (j+1) * conv f (j+1) x)
    t hd (hu.mul_left _) (term_bound hρ hK hN hf ha hb)
    (fun j => continuousOn_const.mul (conv_continuous hc j))
  refine hs.congr_fun (fun j => ?_)
  simp only [LT,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ _ => mul_left_comm _ _ _)

private theorem taylor_shift {w : ℂ} (hρ : 0 < ρ) (hw : ‖w‖ ≤ ρ/4)
    (ha : AnalyticOnNhd ℂ g (closedBall c ρ)) :
    HasSum (fun j : ℕ => coeff g c (j+1) * w^(j+1)) (g (c+w) - g c) := by
  have hz : c+w ∈ ball c ρ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    linarith
  have hs := (hasSum_nat_add_iff' 1).mpr (coeff_series ha hz)
  simpa only [add_sub_cancel_left,Finset.sum_range_one,pow_zero,mul_one,
    coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hs

/-- `lem:flat`. Exact transform argument. The only error is caused by
truncating the domain of the convolution products. -/
theorem LT_exact (hd : 0 < d) (ht : 0 ≤ t) (hρ : 0 < ρ) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (ha : AnalyticOnNhd ℂ g (closedBall c ρ)) (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N)
    (hs : ‖LT t d f‖ ≤ ρ/4) :
    ‖g (c + LT t d f) - g c - LT t d (kernel f (coeff g c))‖ ≤
      (∑' j, E d ρ K j / ρ^j) / ρ * N * Real.exp (-t*d) := by
  have h₁ := taylor_shift hρ hs ha
  have h₂ := LT_kernel t hd.le hρ hK hN hc hf ha hb
  rw [div_mul_eq_mul_div,mul_div_assoc]
  refine (h₁.sub h₂).norm_le_of_bounded
    (((E_summable d K hρ).hasSum.mul_right (N/ρ)).mul_right _) ?_
  intro j
  rw [← mul_sub,norm_mul]
  refine (mul_le_mul (coeff_bound hρ ha hb _)
    (LT_product hd ht hρ hK hc hf hs _) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ,div_mul_eq_div_div]
  ring

end CLRT.Laplace
