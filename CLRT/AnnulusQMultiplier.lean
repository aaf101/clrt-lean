module

public import CLRT.AnnulusQApprox
public import CLRT.AnnulusCriticalCoefficient
public import CLRT.AnnulusExpandCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All-order expansion of the critical multipliers in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

variable {α : ℝ}

private theorem critical_cutoff_series (n J : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hz : zStar hα = 1) :
    ScalarSeries J (knownCritical n α) 1 ∧
    ScalarSeries J (fun q => q*(knownCritical n α q - 1)) ((n:ℝ)+1) := by
  obtain ⟨b,h₀,h₁,hb⟩ := cutoff_series n hα
  rw [hz,one_pow] at h₀
  rw [hz,one_pow,mul_one] at h₁
  constructor
  · obtain ⟨C,hC,hc⟩ := hb J
    refine ⟨b,h₀,C,hC,?_⟩
    filter_upwards [hc] with q hq
    simpa only [mul_comm (b _)] using hq
  obtain ⟨C,hC,hc⟩ := hb (J+1)
  refine ⟨fun i => b (i+1),h₁,C,hC,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with q hq hp
  have he : q*(knownCritical n α q - 1) - (∑ j ∈ range (J+1), (1/q)^j*b (j+1)) =
      q*(knownCritical n α q - ∑ j ∈ range (J+1+1), b j * (1/q)^j) := by
    conv => rhs; rw [Finset.sum_range_succ']
    rw [h₀,pow_zero,mul_one,add_comm _ (1:ℝ),
      ← sub_sub,mul_sub q (_-1),Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; field_simp
  rw [he,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hq hp.le).trans_eq (by
    rw [pow_succ _ (J+1)]
    field_simp)


/-- `sec:rapid`, F.3. Expanding the first multiplier costs one more
order of cutoff calibration because its numerator contains q(c−1). -/
theorem multiplier_series (n J : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hz : zStar hα = 1) :
    ScalarSeries J (fun q => multiplier₀ q (knownCritical n α q)) (-((n:ℝ)+1)) ∧
    ScalarSeries J (fun q => multiplier₁ q (knownCritical n α q)) (-1) ∧
    ScalarSeries J (fun q => multiplier₂ q (knownCritical n α q)) 0 := by
  obtain ⟨hc,hq⟩ := critical_cutoff_series n J hα hz
  have ht := ScalarSeries.inverse_scale J
  have hi := ((ScalarSeries.const J 1).add (hc.mul ht)).inv (by norm_num)
  have he (q : ℝ) (hp : 0 < q) := multiplier_formulas hp
    (show 0 < knownCritical n α q from FirstOrder.cutoff_positive (n+1) hα q)
  constructor
  · have h := ((ScalarSeries.const J (-1)).mul hq).mul hi
    simp only [neg_one_mul,mul_zero,add_zero,inv_one,mul_one] at h
    exact h.congr ((eventually_gt_atTop 0).mono fun q hp => (he q hp).1.symm)
  constructor
  · have h := (ScalarSeries.const J 1).add (((ScalarSeries.const J (-2)).mul hc).mul hi)
    rw [show 1+(-2:ℝ)*1*(1+1*0)⁻¹ = -1 by norm_num] at h
    exact h.congr ((eventually_gt_atTop 0).mono fun q hp => (he q hp).2.1.symm)
  have h := (((ScalarSeries.const J (-1)).mul ht).mul hc).mul hi
  rw [show (-1:ℝ)*0*1*(1+1*0)⁻¹ = 0 by norm_num] at h
  exact h.congr ((eventually_gt_atTop 0).mono fun q hp => (he q hp).2.2.symm)

end CLRT.Annulus
