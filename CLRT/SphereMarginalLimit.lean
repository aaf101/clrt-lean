module

public import CLRT.SphereMarginalDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dominated convergence argument at the positive endpoint in `sec:Fproperties`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.SphereMarginal
open Real

open ProbabilityTheory

variable {k n : ℕ} {x t ρ : ℝ}


def kernel (ρ t s : ℝ) := exp (-s) * s^ρ * (2-s/t)^ρ

theorem kernel_limit (hρ : -1 < ρ) :
    Tendsto (fun t => ∫ s in Ioo (0:ℝ) t, kernel ρ t s) atTop
      (𝓝 (2^ρ * Gamma (ρ+1))) := by
  have hp : 0 < ρ+1 := by linarith
  let B (s : ℝ) := exp (-s) * s^ρ
  have hi : IntegrableOn B (Ioi 0) := by
    simpa only [add_sub_cancel_right] using GammaIntegral_convergent hp
  have he : ∀ t, (∫ s in Ioo (0:ℝ) t, kernel ρ t s) =
      ∫ s in Ioi (0:ℝ), (Iio t).indicator (kernel ρ t) s := by
    intro t
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio]
  simp_rw [he]
  rw [mul_comm,Gamma_eq_integral hp,←integral_mul_const,add_sub_cancel_right]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => B s * (1+2^ρ)) ?_ ?_ (hi.integrable.mul_const _) ?_
  · refine Eventually.of_forall fun t => ?_
    have hm : Measurable (kernel ρ t) := by unfold kernel; fun_prop
    exact (hm.indicator measurableSet_Iio).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hB : 0 ≤ B s := by unfold B; positivity
    by_cases h : s < t
    · have h₁ : 1 ≤ 2-s/t := by linarith [(div_lt_one ht).mpr h]
      have h₂ : 2-s/t ≤ 2 := sub_le_self _ (div_nonneg hs.le ht.le)
      have h₃ : 0 ≤ 2-s/t := zero_le_one.trans h₁
      rw [indicator_of_mem (show s ∈ Iio t from h),
        Real.norm_of_nonneg (show 0 ≤ kernel ρ t s by unfold kernel; positivity)]
      apply mul_le_mul_of_nonneg_left _ hB
      rcases le_total ρ 0 with hr|hr
      · exact (rpow_le_one_of_one_le_of_nonpos h₁ hr).trans (le_add_of_nonneg_right (by positivity))
      · exact (rpow_le_rpow h₃ h₂ hr).trans (le_add_of_nonneg_left zero_le_one)
    rw [indicator_of_notMem (show s ∉ Iio t from h),norm_zero]
    positivity
  filter_upwards with s
  have ht : Tendsto (fun t : ℝ => 2-s/t) atTop (𝓝 2) := by
    simpa only [sub_zero,id_eq] using (tendsto_const_nhds (x:=(2:ℝ))).sub
      ((tendsto_const_nhds (x:=s)).div_atTop tendsto_id)
  apply ((ht.rpow_const (p:=ρ) (Or.inl two_ne_zero)).const_mul (B s)).congr'
  filter_upwards [eventually_gt_atTop s] with t h
  exact (indicator_of_mem (show s ∈ Iio t from h) (kernel ρ t)).symm


private theorem kernel_formula (ρ : ℝ) (ht : 0 < t) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) t) :
    exp (-t) * t^(ρ+1) * (|-(1/t)| * (exp (t*(1-s/t)) * (1-(1-s/t)^2)^ρ)) =
      kernel ρ t s := by
  have hp : 0 < s := hs.1
  have hv : 0 ≤ 2-s/t := by linarith [(div_lt_one ht).mpr hs.2]
  have he : 1-(1-s/t)^2 = (s/t)*(2-s/t) := by ring
  have hf : exp (t*(1-s/t)) = exp t * exp (-s) := by
    rw [←exp_add,show t*(1-s/t) = t + -s by field_simp; ring]
  rw [abs_neg,abs_of_pos (one_div_pos.mpr ht),he,Real.mul_rpow (by positivity) hv,
    Real.div_rpow hp.le ht.le,hf,exp_neg t,Real.rpow_add_one ht.ne',kernel]
  have hpow : 0 < t^ρ := by positivity
  field_simp

theorem change_variable (ρ : ℝ) (ht : 0 < t) :
    exp (-t) * t^(ρ+1) * (∫ u in Ioo (0:ℝ) 1, exp (t*u) * (1-u^2)^ρ) =
      ∫ s in Ioo (0:ℝ) t, kernel ρ t s := by
  let S := Ioo (0:ℝ) t
  let g := fun s => 1-s/t
  have he : g '' S = Ioo (0:ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨sub_pos.mpr ((div_lt_one ht).mpr hs.2),sub_lt_self _ (div_pos hs.1 ht)⟩
    intro hu
    refine ⟨(1-u)*t,⟨mul_pos (sub_pos.mpr hu.2) ht,
      mul_lt_of_lt_one_left ht (sub_lt_self _ hu.1)⟩,?_⟩
    unfold g
    rw [mul_div_cancel_right₀ _ ht.ne',sub_sub_cancel]
  have hd : ∀ s ∈ S, HasDerivWithinAt g (-(1/t)) S s := fun s _ =>
    (((hasDerivAt_id' s).div_const t).const_sub 1).hasDerivWithinAt
  have hm : StrictAntiOn g S := fun _ _ _ _ h => sub_lt_sub_left (div_lt_div_of_pos_right h ht) _
  rw [←he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injOn,
    ←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hs => kernel_formula ρ ht hs

theorem positive_limit (hρ : -1 < ρ) :
    Tendsto (fun t => exp (-t) * t^(ρ+1) *
      (∫ u in Ioo (0:ℝ) 1, exp (t*u) * (1-u^2)^ρ)) atTop (𝓝 (2^ρ * Gamma (ρ+1))) :=
  (kernel_limit hρ).congr' ((eventually_gt_atTop 0).mono fun _ ht =>
    (change_variable ρ ht).symm)

end CLRT.SphereMarginal
