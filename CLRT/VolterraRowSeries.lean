module

public import CLRT.VolterraRowRegular

/-!
# Summation of the triangular Volterra iterates
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Finset (range mem_range)
namespace CLRT.Volterra

variable {ω : ℂ} {d x : ℝ} {K : Rows}

private theorem weighted_sum {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {u : ℕ → ℝ}
    (hω : 0 < ω.re) (hf : ∀ j, ContinuousOn (f j) (Icc 0 1))
    (h : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, ‖f j t‖ ≤ u j) (hu : Summable u)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasSum (fun j => f j t) (g t)) :
    HasSum (fun j => ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * f j t)
      (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * g t) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply hasSum_integral_of_dominated_convergence (fun j (t : ℝ) => ‖(t:ℂ)^(ω-1)‖ * u j)
  · exact fun j => (weighted_integrable hω (hf j)).1.aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h j t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  · exact ae_of_all _ fun t => hu.mul_left _
  · simp_rw [tsum_mul_left]
    exact (cpow_integrable hω).1.norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hg t (Ioc_subset_Icc_self ht)).mul_left _

/-- The row operator commutes with summation under a common summable
bound for the prefix, even when the time weight is unbounded at zero. -/
theorem applyRows_sum (hω : 0 < ω.re) (hK : RowContinuous K d)
    {b : ℕ → ℕ → ℝ → ℂ} {f : ℕ → ℝ → ℂ} {u : ℕ → ℝ} {n : ℕ}
    (hc : ∀ j m, ContinuousOn (b j m) (Icc 0 d)) (hu : Summable u)
    (hb : ∀ j, ∀ m ≤ n, ∀ y ∈ Icc 0 d, ‖b j m y‖ ≤ u j)
    (hf : ∀ m ≤ n, ∀ y ∈ Icc 0 d, HasSum (fun j => b j m y) (f m y))
    (hx : x ∈ Icc 0 d) :
    HasSum (fun j => applyRows K ω (b j) n x) (applyRows K ω f n x) := by
  by_cases hn : n = 0
  · simp [hn,applyRows,hasSum_zero]
  simp only [applyRows,ite_eq_right hn]
  have hc' : ContinuousOn (fun t : ℝ => ∑ m ∈ range (n+1), ‖K n m x t‖) (Icc 0 1) := by
    apply continuousOn_finsetSum
    intro m hm
    exact ((hK n m (Nat.lt_succ_iff.mp (mem_range.mp hm))).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)).norm
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  refine HasSum.mul_left _ (weighted_sum (u := fun j => B * u j) hω ?_ ?_ (hu.mul_left B) ?_)
  · intro j
    exact (continuous_action hK (hc j) n).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)
  · intro j t ht
    have h₀ := (norm_nonneg _).trans (hb j 0 (Nat.zero_le _) _ hx)
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hB t ht)) h₀)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j m (Nat.lt_succ_iff.mp (mem_range.mp hm))
      _ (scaled_mem hx ht)) (norm_nonneg _)
  · intro t ht
    exact hasSum_sum (fun m hm =>
      (hf m (Nat.lt_succ_iff.mp (mem_range.mp hm)) _ (scaled_mem hx ht)).mul_left _)

end CLRT.Volterra
