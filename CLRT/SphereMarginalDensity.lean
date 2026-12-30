module

public import CLRT.SphereMarginalBeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coordinate density, even moments and half-interval integrals in `sec:Fproperties`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.SphereMarginal
open Real

open ProbabilityTheory

variable {k n : ℕ} {x t ρ : ℝ}


private theorem split_integral (n : ℕ) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun x => density (n+2) x * f x) (Ioo (0:ℝ) 1))
    (hg : IntegrableOn (fun x => density (n+2) x * f (-x)) (Ioo (0:ℝ) 1)) :
    (∫ x in Ioo (-1:ℝ) 1, density (n+2) x * f x) =
      ∫ x in Ioo (0:ℝ) 1, density (n+2) x * (f x + f (-x)) := by
  let F := fun x => density (n+2) x * f x
  have hi : IntervalIntegrable F volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr hf)
  have hj : IntervalIntegrable F volume (-1) 0 := by
    apply IntervalIntegrable.symm
    rw [IntervalIntegrable.iff_comp_neg,neg_zero,neg_neg,
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
    simpa only [F,density_neg] using hg
  have he := intervalIntegral.integral_add_adjacent_intervals hj hi
  have hn := intervalIntegral.integral_comp_neg (a:=0) (b:=1) F
  rw [neg_zero] at hn
  rw [← hn,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at he
  simp only [integral_Ioc_eq_integral_Ioo,F,density_neg] at he
  simp_rw [mul_add]
  rw [←he,integral_add hf hg,add_comm]

theorem coordinate_mass (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    (directions (n+2)).real (coord ⁻¹' S) =
      ∫ x in Ioo (-1:ℝ) 1, S.indicator (density (n+2)) x := by
  let f : ℝ → ℝ := S.indicator 1
  have hm : Measurable f := measurable_const.indicator hS
  have hi : Integrable (fun u => f (coord u)) (directions (n+2)) :=
    (integrable_const 1).indicator (hS.preimage (coord_meas n))
  have hp : IntegrableOn (fun x => density (n+2) x * f x) (Ioo (0:ℝ) 1) := by
    have he : (fun x => density (n+2) x * f x) = S.indicator (density (n+2)) := by
      funext x; simp only [f,indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]
    rw [he]
    exact (density_integrable n).indicator hS
  have hn : IntegrableOn (fun x => density (n+2) x * f (-x)) (Ioo (0:ℝ) 1) := by
    have he : (fun x => density (n+2) x * f (-x)) =
        (Neg.neg ⁻¹' S).indicator (density (n+2)) := by
      funext x; simp only [f,indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]
      rfl
    rw [he]
    exact (density_integrable n).indicator (hS.preimage measurable_neg)
  have he := (expectation n f hm hi).trans (split_integral n f hp hn).symm
  rw [← integral_indicator_one (hS.preimage (coord_meas n))]
  refine Eq.trans (show (∫ x, (coord ⁻¹' S).indicator (1 : (Fin (n+2) → ℝ) → ℝ) x ∂directions (n+2)) =
    (∫ x, f (coord x) ∂directions (n+2)) from rfl) (he.trans ?_)
  simp only [f,indicator,Pi.one_apply,mul_ite,mul_one,mul_zero]

private theorem gamma_rising (hx : 0 < x) (n : ℕ) :
    Gamma (n+x) = rising x n * Gamma x := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.cast_succ,add_right_comm,Gamma_add_one (by positivity),ih]
    unfold rising
    rw [Finset.prod_range_succ]
    ring

theorem moment_gamma (j : Fin k) (n : ℕ) :
    sphereMoment j n = Gamma (n+1/2) * Gamma ((k:ℝ)/2) /
      (Gamma (1/2) * Gamma (n + (k:ℝ)/2)) := by
  have hk : (0:ℝ) < k / 2 := div_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)) zero_lt_two
  rw [sphere_even_moment,gamma_rising (by norm_num : 0 < (1/2:ℝ)),
    gamma_rising hk]
  have h₁ := Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)
  have h₂ := Gamma_pos_of_pos hk
  have h₃ : 0 < rising ((k:ℝ)/2) n :=
    Finset.prod_pos fun _ _ => add_pos_of_pos_of_nonneg hk (Nat.cast_nonneg _)
  field_simp

end CLRT.SphereMarginal
