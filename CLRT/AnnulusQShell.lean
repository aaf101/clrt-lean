module

public import CLRT.AnnulusQTransition
public import CLRT.AnnulusTailMass
public import CLRT.AnnulusRearrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrated error of radial shells in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

open MeasureTheory Tail Real
open Conditional (gaussian)
variable {B R U : ℝ}

def inverseWeight (n : ℕ) (R U : ℝ) := (Icc R U).indicator (fun t => 1/t^(n+1+2))

private theorem inverse_radial (n : ℕ) (hR : 0 < R) (U : ℝ) :
    RadialWeight (inverseWeight n R U) := by
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Icc,?_,⟨1/R^(n+1+2),?_⟩,U,?_⟩
  · intro x hx
    exact indicator_nonneg (fun r hr => by have := hR.trans_le hr.1; positivity) _
  · intro x _
    by_cases hx : x ∈ Icc R U
    · rw [inverseWeight,indicator_of_mem hx]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hR _)
        (pow_le_pow_left₀ hR.le hx.1 _)
    rw [inverseWeight,indicator_of_notMem hx]
    positivity
  intro x hx
  exact indicator_of_notMem (show x ∉ Icc R U from fun h => hx.not_ge h.2) _

def shell (n : ℕ) (R U : ℝ) (p : Columns (n+2)) :=
  radial (inverseWeight n R U) 0 p.2

theorem shell_nonneg (n : ℕ) (hR : 0 < R) (U : ℝ) (p : Columns (n+2)) :
    0 ≤ shell n R U p :=
  radial_nonneg (inverse_radial n hR U) 0 _

theorem shell_eq {p : Columns (n+2)} (h : strength p.2 ∈ Icc R U) :
    shell n R U p = 1/(strength p.2)^(n+1+2) := by
  rw [shell,radial,inverseWeight,indicator_of_mem h,pow_zero,mul_one]

theorem shell_int (n : ℕ) (hR : 0 < R) (U : ℝ) :
    Integrable (shell n R U) (reference (n+2)) :=
  (radial_integrable _ (inverse_radial n hR U) 0).comp_snd _


private theorem radial_area (n : ℕ) (hR : 0 < R) (hu : R ≤ U) :
    (∫ t in Ioi (0:ℝ), inverseWeight n R U t * t^(n+1+0)) ≤ 1/R := by
  have he : (Icc R U) ⊆ Ioi (0:ℝ) := fun _ ht => hR.trans_le ht.1
  have hc : ContinuousOn (fun y => 1/y^2) (Icc R U) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ hy => (pow_pos (hR.trans_le hy.1) _).ne')
  have hb := inverse_square_bound zero_le_one hR hu hc
    (fun t _ => le_of_eq (abs_of_nonneg (by positivity)))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi he
    (fun x hx => by rw [inverseWeight,indicator_of_notMem hx.2,zero_mul])]
  apply le_trans _ ((le_abs_self _).trans hb)
  apply le_of_eq
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hp := hR.trans_le ht.1
  dsimp only
  rw [inverseWeight,indicator_of_mem ht,Nat.add_zero,pow_add]
  field_simp
  simp [pow_succ]

/-- `sec:rapid`, F.4. The polar Jacobian reduces the spatial majorant on
each shell to the integral of the inverse square, with a dimension-dependent
constant independent of the truncation radius. -/
theorem shell_integral (n : ℕ) (hR : 0 < R) (hu : R ≤ U) :
    (∫ p, shell n R U p ∂reference (n+2)) ≤ spatialFactor n * (1/R) := by
  unfold shell reference
  rw [integral_fun_snd,probReal_univ,one_smul,radial_exact]
  exact mul_le_mul_of_nonneg_left (radial_area n hR hu) (spatialFactor_nonneg n)

end Critical
end CLRT.Annulus
