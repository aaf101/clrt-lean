module

public import CLRT.SpectralFlowDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Scale

variable {F G : ℝ → ℝ → ℝ} {C M : ℝ}

/-- `eq:profile`. Taking a difference retains both boundary conditions and the growth rate. -/
theorem Flow.sub (hF : Flow C M F) (hG : Flow C M G) :
    Flow C M (fun s y => F s y - G s y) := by
  have ht (s y : ℝ) : deriv (fun t => F t y - G t y) s =
      deriv (fun t => F t y) s - deriv (fun t => G t y) s :=
    deriv_fun_sub (hF.time y s) (hG.time y s)
  have hy (s : ℝ) : deriv (fun y => F s y - G s y) =
      (fun y => deriv (F s) y - deriv (G s) y) := by
    funext y
    exact deriv_fun_sub ((hF.space s).differentiable (by decide) y)
      ((hG.space s).differentiable (by decide) y)
  have hyy (s y : ℝ) : deriv (deriv (fun y => F s y - G s y)) y =
      deriv (deriv (F s)) y - deriv (deriv (G s)) y := by
    rw [hy]
    exact deriv_fun_sub ((hF.space s).deriv' (n := 1) |>.differentiable one_ne_zero y)
      ((hG.space s).deriv' (n := 1) |>.differentiable one_ne_zero y)
  refine ⟨hF.continuous.sub hG.continuous,?_,?_,?_,fun s => (hF.space s).sub (hG.space s),
    fun y => (hF.time y).sub (hG.time y),?_,?_,?_,?_⟩
  · simp only [ht]
    exact hF.continuousTime.sub hG.continuousTime
  · simp only [hy]
    exact hF.continuousSpace.sub hG.continuousSpace
  · simp only [hyy]
    exact hF.continuousSecond.sub hG.continuousSecond
  · intro s y
    rw [ht,hyy,hy]
    linarith only [hF.equation s y,hG.equation s y]
  · intro s
    simp only [hy,hF.left,hG.left,sub_zero]
  · intro s
    rw [hF.right,hG.right,sub_zero]
  · obtain ⟨K,hK,hk⟩ := hF.growth
    obtain ⟨L,hL,hl⟩ := hG.growth
    refine ⟨K+L,by positivity,?_⟩
    filter_upwards [hk,hl] with s hs hs'
    intro y hy'
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hs y hy') (hs' y hy'))


/-- `eq:profile`. Constant multiples satisfy the same equation. -/
theorem Flow.smul (hF : Flow C M F) (a : ℝ) : Flow C M (fun s y => a * F s y) := by
  have ht (s y : ℝ) : deriv (fun t => a * F t y) s = a * deriv (fun t => F t y) s :=
    deriv_const_mul_field a
  have hy (s : ℝ) : deriv (fun y => a * F s y) = (fun y => a * deriv (F s) y) :=
    funext fun _ => deriv_const_mul_field a
  have hyy (s y : ℝ) : deriv (deriv (fun y => a * F s y)) y = a * deriv (deriv (F s)) y := by
    rw [hy,deriv_const_mul_field]
  refine ⟨continuous_const.mul hF.continuous,?_,?_,?_,
    fun s => contDiff_const.mul (hF.space s),fun y => differentiable_const a |>.mul (hF.time y),
    ?_,?_,?_,?_⟩
  · simp only [ht]
    exact continuous_const.mul hF.continuousTime
  · simp only [hy]
    exact continuous_const.mul hF.continuousSpace
  · simp only [hyy]
    exact continuous_const.mul hF.continuousSecond
  · intro s y
    rw [ht,hyy,hy]
    linear_combination a * hF.equation s y
  · intro s
    simp only [hy,hF.left,mul_zero]
  · intro s
    rw [hF.right,mul_zero]
  · obtain ⟨K,hK,hk⟩ := hF.growth
    refine ⟨(|a|+1)*K,by positivity,?_⟩
    filter_upwards [hk] with s hs
    intro y hy'
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (hs y hy') (abs_nonneg _) (by positivity)


/-- `eq:profile`. Arbitrary real translations in log time preserve the
equation and affect only the constant in the backward growth estimate. -/
theorem Flow.translate (hF : Flow C M F) (h : ℝ) : Flow C M (fun s y => F (s+h) y) := by
  have hp : Continuous (fun p : ℝ × ℝ => (p.1+h,p.2)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have ht (s y : ℝ) : deriv (fun t => F (t+h) y) s = deriv (fun t => F t y) (s+h) :=
    deriv_comp_add_const (fun t => F t y) h s
  refine ⟨hF.continuous.comp hp,?_,hF.continuousSpace.comp hp,hF.continuousSecond.comp hp,
    fun s => hF.space (s+h),fun y => (hF.time y).comp (differentiable_id.add_const h),
    ?_,fun s => hF.left (s+h),fun s => hF.right (s+h),?_⟩
  · simp only [ht]
    exact hF.continuousTime.comp hp
  · intro s y
    rw [ht]
    exact hF.equation (s+h) y
  · obtain ⟨K,hK,hk⟩ := hF.growth
    refine ⟨K * Real.exp (-(M/2)*h),by positivity,?_⟩
    filter_upwards [(tendsto_atBot_add_const_right atBot h tendsto_id).eventually hk] with s hs
    intro y hy
    refine (hs y hy).trans_eq ?_
    simp only [id_eq,mul_add,Real.exp_add]
    ring

end CLRT.Scale
