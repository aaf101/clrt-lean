module

public import CLRT.PlugSizeTangent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditioning on residual variance in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

open Rearrange

private theorem chi_tail_cont (n : ℕ) : Continuous (tail (chiSqLaw (n+1))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContinuousOn (tail (chiSqLaw (n+1))) (Ici (x-1)) :=
    (integrable_const (1:ℝ) (μ := chiSqLaw (n+1))).integrableOn.continuousOn_Ici_primitive_Ioi
  exact h.continuousAt (Ici_mem_nhds (by linarith))

theorem Ftail_integral (n m : ℕ) (c : ℝ) :
    Ftail (n+1) (m+1) c =
      ∫ x, tail (chiSqLaw (n+1)) (c*(x/((m:ℝ)+1))*((n:ℝ)+1)) ∂chiSqLaw (m+1) := by
  let E := {p : ℝ × ℝ | c < (p.1/((n:ℝ)+1))/(p.2/((m:ℝ)+1))}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hi : Integrable (E.indicator 1) ((chiSqLaw (n+1)).prod (chiSqLaw (m+1))) :=
    (integrable_const (1:ℝ)).indicator hE
  unfold Ftail
  push_cast
  rw [← integral_indicator_one hE,integral_prod_symm _ hi]
  refine integral_congr_ae ?_
  filter_upwards [chi_pos m] with x hx
  let y := c*(x/((m:ℝ)+1))*((n:ℝ)+1)
  have he (v : ℝ) : (v,x) ∈ E ↔ v ∈ Ioi y := by
    simp only [E,Set.mem_ofPred_eq,y,Set.mem_Ioi]
    rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  rw [tail_eq,← integral_indicator_one measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ (fun v => by
    simp only [Set.indicator,he,Pi.one_apply,y]))

private theorem chi_tail_le (n : ℕ) (x : ℝ) :
    ‖tail (chiSqLaw (n+1)) x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,tail_eq,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private theorem tail_int (n m : ℕ) (c : ℝ) :
    Integrable (fun x => tail (chiSqLaw (n+1)) (c*(x/((m:ℝ)+1))*((n:ℝ)+1)))
      (chiSqLaw (m+1)) :=
  Integrable.of_bound (((chi_tail_cont n).comp (by fun_prop :
    Continuous (fun x => c*(x/((m:ℝ)+1))*((n:ℝ)+1)))).aestronglyMeasurable) 1
      (ae_of_all _ fun _ => chi_tail_le _ _)

theorem Ftail_strictAnti (n m : ℕ) :
    StrictAntiOn (Ftail (n+1) (m+1)) (Ici 0) := by
  intro x hx y hy hxy
  rw [Ftail_integral,Ftail_integral]
  apply integral_strict (tail_int _ _ _) (tail_int _ _ _)
  filter_upwards [chi_pos m] with d hd
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  exact chiSqLaw_tail_strict n (by change 0 ≤ _;positivity) (by change 0 ≤ _; positivity)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hxy (by positivity)) (by positivity))

theorem Ftail_continuous (n m : ℕ) : Continuous (Ftail (n+1) (m+1)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt
  rw [show Ftail (n+1) (m+1) = _ from funext (Ftail_integral n m)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall (fun c => (tail_int n m c).aestronglyMeasurable))
    (Eventually.of_forall (fun _ => ae_of_all _ (fun _ => chi_tail_le n _)))
    (integrable_const _) ?_
  exact ae_of_all _ (fun d => ((chi_tail_cont n).continuousAt.tendsto.comp
    ((tendsto_id.mul_const _).mul_const _)))

theorem Ftail_zero (n m : ℕ) : Tendsto (Ftail (n+1) (m+1)) atTop (𝓝 0) := by
  have he : 0 = ∫ _x, (0:ℝ) ∂chiSqLaw (m+1) := by simp
  rw [he]
  rw [show Ftail (n+1) (m+1) = _ from funext (Ftail_integral n m)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall (fun c => (tail_int n m c).aestronglyMeasurable))
    (Eventually.of_forall (fun _ => ae_of_all _ (fun _ => chi_tail_le n _)))
    (integrable_const _) ?_
  filter_upwards [chi_pos m] with d hd
  have h := (tendsto_id.atTop_mul_const
    (show 0 < d/((m:ℝ)+1) by positivity)).atTop_mul_const
      (show 0 < (n:ℝ)+1 by positivity)
  exact tendsto_integral_Ioi_zero (μ:=chiSqLaw (n+1)) (f:=fun _ => (1:ℝ)) h

/-- Finite residual variance estimation raises the limiting null
rejection probability strictly above the nominal index. -/
theorem Ftail_strict {m : ℕ} (hm : 0 < m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    γ < Ftail 1 m (zStar hγ^2) := by
  cases m with
  | zero => contradiction
  | succ m =>
    let s := zStar hγ * ProbabilityTheory.gaussianPDFReal 0 1 (zStar hγ)
    let A := (m:ℝ)+1
    have hA : 0 < A := by unfold A; positivity
    have hi : Integrable (fun x => x/A-1) (chiSqLaw (m+1)) := ((Scale.chi_id_integrable (m+1)).div_const A).sub
      (integrable_const 1)
    have hi' : Integrable (fun x => γ-s*(x/A-1)) (chiSqLaw (m+1)) :=
      (integrable_const _).sub (hi.const_mul s)
    have he : (∫ x, γ-s*(x/A-1) ∂chiSqLaw (m+1)) = γ := by
      rw [integral_sub (integrable_const _) (hi.const_mul s),integral_const_mul,
        integral_sub ((Scale.chi_id_integrable (m+1)).div_const A) (integrable_const _),
        integral_div,Scale.chi_mean]
      change _ - s * (A/A - _) = γ
      simp [div_self hA.ne']
    rw [Ftail_integral 0 m]
    refine he.symm.trans_lt (integral_strict hi' (tail_int 0 m _) ?_)
    have hne : ∀ᵐ x ∂chiSqLaw (m+1), x ≠ A := by rw [ae_iff];simp
    filter_upwards [chi_pos m,hne] with x hx hx'
    simp only [tail_eq,Nat.cast_zero,zero_add,mul_one]
    exact tail_tangent hγ (div_nonneg hx.le hA.le) (fun h => hx'
      ((div_eq_one_iff_eq hA.ne').mp h))

end CLRT.PlugSize
