module

public import CLRT.EigenRegular
public import CLRT.SpectralFlow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projection of the logarithmic heat flow in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

open Scale
variable {M s : ℝ} {F : ℝ → ℝ → ℝ}

/-- Half-interval projection in the conjugated coordinates of `eq:profile`. -/
def coefficient (C a : ℝ) (F : ℝ → ℝ → ℝ) (s : ℝ) :=
  ∫ y in (0:ℝ)..C, weight y * mode a y * F s y

def time (F : ℝ → ℝ → ℝ) (s y : ℝ) := deriv (fun t => F t y) s

private theorem time_cont (h : Flow C M F) (s : ℝ) : Continuous (time F s) :=
  h.continuousTime.comp (continuous_const.prodMk continuous_id)

private theorem coefficient_time (h : Flow C M F) (s a : ℝ) :
    HasDerivAt (coefficient C a F) (coefficient C a (time F) s) s := by
  let G := fun t y => weight y * mode a y * F t y
  let D := fun t y => weight y * mode a y * time F t y
  have hG (t : ℝ) : Continuous (G t) :=
    (weight_cont.mul (mode_cont a)).mul (h.space t).continuous
  have hD : Continuous (Function.uncurry D) :=
    ((weight_cont.mul (mode_cont a)).comp continuous_snd).mul h.continuousTime
  have ht : Continuous (D s) := (weight_cont.mul (mode_cont a)).mul (time_cont h s)
  obtain ⟨L,hL⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_uIcc (a := (0:ℝ)) (b := C))).exists_bound_of_continuousOn hD.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := D) (bound := fun _ => L) (Metric.closedBall_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun t => (hG t).aestronglyMeasurable)
    ((hG s).intervalIntegrable _ _) ht.aestronglyMeasurable ?_ intervalIntegrable_const
    (ae_of_all _ fun y _ t _ => (h.time y t).hasDerivAt.const_mul _)).2
  exact ae_of_all _ fun y hy t h₁ => hL (t,y) ⟨h₁,uIoc_subset_uIcc hy⟩


private def W (a : ℝ) (g : ℝ → ℝ) (y : ℝ) :=
  weight y * deriv g y * mode a y - weight y * deriv (mode a) y * g y

private theorem wronskian (h : Flow C M F) (s a y : ℝ) :
    HasDerivAt (W a (F s))
      (2 * (weight y * mode a y * time F s y) +
        (1+2*a) * (weight y * mode a y * F s y)) y := by
  have hg := (h.space s).differentiable_deriv_two y
  have hu := (h.space s).differentiable (by norm_num) y
  have hd := (((weight_deriv y).fun_mul hg.hasDerivAt).fun_mul
    (mode_diff a y).hasDerivAt).fun_sub ((mode_flux a y).fun_mul hu.hasDerivAt)
  convert hd using 1
  · rfl
  unfold time
  linarith only [congrArg (fun t => t * weight y * mode a y) (h.equation s y)]

theorem coefficient_deriv (h : Flow C M F) (ha : Root C a) (s : ℝ) :
    HasDerivAt (coefficient C a F) ((-1/2-a)*coefficient C a F s) s := by
  have ht := weight_cont.mul (mode_cont a)
  have hu : IntervalIntegrable (fun y => weight y * mode a y * time F s y) volume 0 C := (ht.mul (time_cont h s)).intervalIntegrable (μ := volume) 0 C
  have hv : IntervalIntegrable (fun y => weight y * mode a y * F s y) volume 0 C := (ht.mul (h.space s).continuous).intervalIntegrable (μ := volume) 0 C
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := C) (fun y _ => wronskian h s a y)
    ((hu.const_mul 2).add (hv.const_mul (1+2*a)))
  rw [intervalIntegral.integral_add (hu.const_mul 2) (hv.const_mul (1+2*a)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hd
  simp only [W,ha.2,h.right,h.left,mode_left,mul_zero,zero_mul,sub_zero] at hd
  convert coefficient_time h s a using 1
  unfold coefficient
  linarith only [hd]


theorem coefficient_eq (h : Flow C M F) (ha : Root C a) (s : ℝ) :
    coefficient C a F s = exp ((-1/2-a)*s) * coefficient C a F 0 := by
  let d := -1/2-a
  let g := fun t => coefficient C a F t * exp (-d*t)
  have h' (t : ℝ) : HasDerivAt g 0 t := by
    have ht := (coefficient_deriv h ha t).fun_mul (((hasDerivAt_id' t).const_mul (-d)).exp)
    convert ht using 1
    unfold d
    ring
  have ht := is_const_of_deriv_eq_zero (fun t => (h' t).differentiableAt)
    (fun t => (h' t).deriv) s 0
  unfold g at ht
  rw [mul_zero,exp_zero,mul_one,neg_mul,exp_neg,← div_eq_mul_inv,
    div_eq_iff (exp_pos _).ne',mul_comm (coefficient C a F 0)] at ht
  exact ht

private theorem coefficient_bound (h : Flow C M F) (hC : 0 < C) (a : ℝ) :
    ∃ A : ℝ, ∀ᶠ s : ℝ in atBot, |coefficient C a F s| ≤ A * exp (-(M/2)*s) := by
  obtain ⟨K,hK,hg⟩ := h.growth
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := C)).exists_bound_of_continuousOn
    (weight_cont.mul (mode_cont a)).continuousOn
  refine ⟨C*(B*K),?_⟩
  filter_upwards [hg] with s hs
  have ht : |coefficient C a F s| ≤ B*(K*exp (-(M/2)*s))*|C-0| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hC.le] at hy
    have hy' := Ioc_subset_Icc_self hy
    rw [norm_mul,Real.norm_eq_abs (F s y)]
    exact mul_le_mul (hB _ hy') (hs _ hy') (abs_nonneg _) ((norm_nonneg _).trans (hB _ hy'))
  rw [sub_zero,abs_of_pos hC] at ht
  exact ht.trans_eq (by ring)


theorem coefficient_zero (h : Flow C M F) (hC : 0 < C) (ha : Root C a)
    (hm : M < 1+2*a) (s : ℝ) : coefficient C a F s = 0 := by
  suffices he : coefficient C a F 0 = 0 by rw [coefficient_eq h ha,he,mul_zero]
  by_contra hn
  obtain ⟨A,hA⟩ := coefficient_bound h hC a
  have ht : Tendsto (fun t : ℝ => exp ((-1/2-a+M/2)*t)) atBot atTop :=
    tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg (by linarith only [hm] : -1/2-a+M/2 < 0))
  obtain ⟨t,hl,hu⟩ := (hA.and (ht.eventually
    (eventually_gt_atTop (A / |coefficient C a F 0|)))).exists
  apply hu.not_ge
  rw [le_div_iff₀ (abs_pos.mpr hn),show (-1/2-a+M/2)*t = (-1/2-a)*t - -(M/2)*t by ring,
    exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  rwa [coefficient_eq h ha,abs_mul,abs_of_pos (exp_pos _)] at hl

end CLRT.Eigen

