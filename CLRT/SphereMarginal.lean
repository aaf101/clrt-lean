module

public import CLRT.SphereMarginalLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Direct asymptotic calculation from the coordinate density in `sec:Fproperties`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.SphereMarginal
open Real

open ProbabilityTheory

variable {k n : ℕ} {x t ρ : ℝ}


def negativePart (k : ℕ) (t : ℝ) :=
  ∫ u in Ioo (0:ℝ) 1, density k u * exp (t*(-u))

theorem negative_bound (n : ℕ) (ht : 0 ≤ t) :
    negativePart (n+2) t ∈ Icc (0:ℝ) (1/2) := by
  have hn : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), 0 ≤ density (n+2) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (density_pos (by omega) ⟨lt_trans (by norm_num) hu.1,hu.2⟩).le
  refine ⟨integral_nonneg_of_ae (hn.mono fun _ h => mul_nonneg h (exp_pos _).le),?_⟩
  rw [←half_mass n]
  refine integral_mono_of_nonneg (hn.mono fun _ h => mul_nonneg h (exp_pos _).le)
    (density_integrable n) ?_
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioo] with u h hu
  exact mul_le_of_le_one_right h (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht
    (neg_nonpos.mpr hu.1.le)))

theorem negative_limit (n : ℕ) (p : ℝ) :
    Tendsto (fun t => exp (-t) * t^p * negativePart (n+2) t) atTop (𝓝 0) := by
  have hz : Tendsto (fun t => exp (-t) * t^p) atTop (𝓝 0) := by
    simpa only [one_mul,exp_neg,div_eq_inv_mul] using
      (isLittleO_rpow_exp_pos_mul_atTop p zero_lt_one).tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (by positivity) (negative_bound n ht.le).1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact mul_le_of_le_one_right (by positivity) ((negative_bound n ht.le).2.trans (by norm_num))

theorem split (j : Fin (n+2)) (ht : 0 ≤ t) :
    sphereF j (t^2) =
      normFactor (n+2) * (∫ u in Ioo (0:ℝ) 1, exp (t*u) * (1-u^2)^(exponent (n+2))) +
        negativePart (n+2) t := by
  let f (u : ℝ) := exp (t*u)
  have eq : sphereF j (t^2) = ∫ u, f (coord u) ∂directions (n+2) := by
    rw [show sphereF j (t^2) = sphereF (0 : Fin (n+2)) (t^2) by
      rw [sphereF_series j (sq_nonneg t),sphereF_series 0 (sq_nonneg t)],sphereF,sqrt_sq ht]
    rfl
  have hi : Integrable (fun u => f (coord u)) (directions (n+2)) := by
    by_contra h
    rw [integral_undef h] at eq
    exact (sphereF_pos j (sq_nonneg t)).ne' eq
  have hp : IntegrableOn (fun x => density (n+2) x * f x) (Ioo (0:ℝ) 1) := by
    apply (density_integrable n).integrable.mul_bdd (c:=exp t) (by unfold f; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (show 0 ≤ f u from (exp_pos _).le)]
    exact exp_le_exp.mpr (mul_le_of_le_one_right ht hu.2.le)
  have hn : IntegrableOn (fun x => density (n+2) x * f (-x)) (Ioo (0:ℝ) 1) := by
    apply (density_integrable n).integrable.mul_bdd (c:=1) (by unfold f; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (show 0 ≤ f (-u) from (exp_pos _).le)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr hu.1.le))
  rw [eq,expectation n f (by unfold f; fun_prop) hi]
  simp_rw [mul_add]
  rw [integral_add hp hn,←integral_const_mul]
  apply congrArg (· + negativePart (n+2) t)
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  unfold density f
  ring


/-- Direct proof of the leading constant in `eq:Fasymptotic` using
the gamma density after rescaling distance from the positive endpoint. -/
theorem density_limit (j : Fin (n+2)) :
    Tendsto (fun t : ℝ => exp (-t) * t ^ ((((n+2:ℕ):ℝ) - 1) / 2) * sphereF j (t^2))
      atTop (𝓝 ((2:ℝ)^((((n+2:ℕ):ℝ)-3)/2) * Gamma (((n+2:ℕ):ℝ)/2) / √Real.pi)) := by
  have he : normFactor (n+2) * (2^exponent (n+2) * Gamma (exponent (n+2)+1)) + 0 =
      (2:ℝ)^((((n+2:ℕ):ℝ)-3)/2) * Gamma (((n+2:ℕ):ℝ)/2) / √Real.pi := by
    have hg := Gamma_pos_of_pos (show 0 < (((n+2:ℕ):ℝ)-1)/2 by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
    rw [exponent_add,normFactor,add_zero,exponent]
    field_simp
  rw [←he,←exponent_add]
  have hh := positive_limit (exponent_gt (show 2 ≤ n+2 by omega))
  apply ((hh.const_mul (normFactor (n+2))).add (negative_limit n (exponent (n+2)+1))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [split j ht.le]
  ring

end CLRT.SphereMarginal
