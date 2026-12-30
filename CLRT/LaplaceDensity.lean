module

public import CLRT.LaplaceDensityTransform
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normal convergence of the inverse density and termwise integration
of its Laplace transform in `lem:cal`. -/

@[expose] public section
noncomputable section
open Set Filter Metric Topology MeasureTheory
namespace CLRT.Laplace

variable {B : ℂ → ℂ → ℂ} {R d : ℝ}

private def densityTerm (B : ℂ → ℂ → ℂ) (j : ℕ) (r : ℂ) : ℂ :=
  Singularity.coeff (fun w => Volterra.conv (B w) (j+1) r) 0 j / ((j:ℂ)+1)

private theorem term_analytic (hR : 0 < R) (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    (j : ℕ) : AnalyticOnNhd ℂ (densityTerm B j) (ball (0:ℂ) 1) := by
  have h := (((hB.conv j).swap.iterated j).left 0 (mem_ball_self hR))
  exact h.div_const.div_const

private theorem density_bound (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    {ρ M : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hd : d < 1) (hM : 0 ≤ M)
    (hb : ∀ w ∈ ball (0:ℂ) d, ∀ z ∈ closedBall (0:ℂ) ρ, ‖B z w‖ ≤ M)
    (j : ℕ) (r : ℂ) (hr : r ∈ ball (0:ℂ) d) :
    ‖densityTerm B j r‖ ≤ M^(j+1) * ‖r‖^j / (j+1).factorial / ρ^j := by
  have h := Singularity.coeff_bound hρ
    (((hB.conv j).left r (ball_subset_ball hd.le hr)).mono
      (closedBall_subset_ball hρR))
    (fun z hz => Volterra.conv_bound hM (fun w hw => hb w hw z hz) j r hr) j
  have he : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity)
  rw [densityTerm, norm_div, he]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem density_majorant (hR : 0 < R)
    (hB : Regular (ball (0:ℂ) R) (ball 0 1) B) (hd : d < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j : ℕ, ∀ r ∈ ball (0:ℂ) d, ‖densityTerm B j r‖ ≤ u j := by
  have hρ : 0 < R/2 := half_pos hR
  have hρR : R/2 < R := half_lt_self hR
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (hB.continuous.mono (Set.prod_mono (closedBall_subset_ball hρR) (closedBall_subset_ball hd)))
  let M := max 1 K
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hb : ∀ w ∈ ball (0:ℂ) d, ∀ z ∈ closedBall (0:ℂ) (R/2), ‖B z w‖ ≤ M :=
    fun w hw z hz => (hK (z,w) ⟨hz,ball_subset_closedBall hw⟩).trans (le_max_right _ _)
  refine ⟨_,(Real.summable_pow_div_factorial (M/(R/2))).mul_left M,?_⟩
  intro j r hr
  refine (density_bound hB hρ hρR hd hM hb j r hr).trans ?_
  have hr' : ‖r‖ ≤ 1 := by
    rw [mem_ball,dist_zero_right] at hr
    exact (hr.trans hd).le
  calc
    _ ≤ M^(j+1) / j.factorial / (R/2)^j := by
      refine div_le_div_of_nonneg_right (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
        (by positivity)
      · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hr')
      · exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    _ = _ := by rw [pow_succ,div_pow M (R/2)]; ring

/-- `lem:cal`. The inverse density is holomorphic throughout the open
unit disk by normal convergence on every smaller disk. -/
theorem inverseDensity_analytic (hR : 0 < R) (hB : Regular (ball (0:ℂ) R) (ball 0 1) B) :
    AnalyticOnNhd ℂ (inverseDensity B) (ball (0:ℂ) 1) := by
  intro z hz
  obtain ⟨d,hd,h₁⟩ := exists_between (mem_ball.mp hz)
  obtain ⟨u,hu,hb⟩ := density_majorant hR hB h₁
  have ht (j : ℕ) : DifferentiableOn ℂ (densityTerm B j) (ball 0 d) :=
    (term_analytic hR hB j).differentiableOn.mono (ball_subset_ball h₁.le)
  exact (Complex.differentiableOn_tsum_of_summable_norm hu ht isOpen_ball hb).analyticAt
    (isOpen_ball.mem_nhds (mem_ball.mpr hd))

private theorem sum_LT {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {D : ℝ}
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) D) (hu : Summable u)
    (hb : ∀ j, ∀ r ∈ ball (0:ℂ) D, ‖f j r‖ ≤ u j)
    (hf : ∀ j, ContinuousOn (f j) (ball (0:ℂ) D)) :
    HasSum (fun j => LT t d (f j)) (LT t d (fun r => ∑' j, f j r)) := by
  let e := fun r : ℝ => Complex.exp (-(t:ℂ)*r)
  have he : Continuous e := by unfold e; fun_prop
  have hsub : MapsTo Complex.ofReal (Icc (0:ℝ) d) (ball 0 D) := by
    intro r hr
    rw [mem_ball, dist_zero_right, Complex.norm_of_nonneg hr.1]
    exact hr.2.trans_lt hd.2
  simp_rw [LT, intervalIntegral.integral_of_le hd.1.le]
  apply hasSum_integral_of_dominated_convergence (fun j r => ‖e r‖ * u j)
  · intro j
    have hc := he.continuousOn.mul ((hf j).comp Complex.continuous_ofReal.continuousOn hsub)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j _ (hsub (Ioc_subset_Icc_self hr))) (norm_nonneg _)
  · exact ae_of_all _ (fun _ => hu.mul_left _)
  · simp_rw [tsum_mul_left]
    exact (he.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (Summable.of_norm_bounded hu
      (fun j => hb j _ (hsub (Ioc_subset_Icc_self hr)))).hasSum.mul_left _

/-- `lem:cal`. The truncated Laplace transform of the inverse density
is the sum of the coefficients of the truncated transform of each
convolution. Both interchanges hold for every real Laplace parameter. -/
theorem inverseDensity_LT (hR : 0 < R) (hB : Regular (ball (0:ℂ) R) (ball 0 1) B)
    (t : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j : ℕ => Singularity.coeff (fun w =>
      LT t d (Volterra.conv (B w) (j+1))) 0 j / ((j:ℂ)+1))
      (LT t d (inverseDensity B)) := by
  obtain ⟨D,hD,h₁⟩ := exists_between hd.2
  obtain ⟨u,hu,hb⟩ := density_majorant hR hB h₁
  have hs := sum_LT (f := densityTerm B) t ⟨hd.1,hD⟩ hu hb
    (fun j => (term_analytic hR hB j).continuousOn.mono (ball_subset_ball h₁.le))
  refine hs.congr_fun fun j => ?_
  rw [(hB.conv j).coeff_LT t hd (mem_ball_self hR) j]
  simp only [densityTerm, LT, ← mul_div_assoc, intervalIntegral.integral_div]

end CLRT.Laplace
