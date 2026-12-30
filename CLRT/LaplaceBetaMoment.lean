module

public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The beta weight in the Laplace calibration

The mass and first moment determine the leading term of H and the
derivative that fixes the correction at the origin.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT.Laplace

variable {p b : ℝ}

/-- `lem:cal`. Normalization of the unscaled beta weight. -/
theorem beta_mass (hp : 0 < p) (hb : 0 < b) :
    (∫ t in Ioo (0:ℝ) 1, t^(p-1) * (1-t)^(b-1)) =
      Real.Gamma p * Real.Gamma b / Real.Gamma (p+b) := by
  have h : (∫ t in Ioo (0:ℝ) 1, 1 / beta p b * t^(p-1) * (1-t)^(b-1)) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae,← lintegral_betaPDF,lintegral_betaPDF_eq_one hp hb,
      ENNReal.toReal_one]
    · apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro t ht
      exact mul_nonneg (mul_nonneg (one_div_pos.mpr (beta_pos hp hb)).le
        (Real.rpow_nonneg ht.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    · fun_prop
  simp_rw [mul_assoc,integral_const_mul,one_div] at h
  rw [← div_eq_inv_mul,div_eq_one_iff_eq (beta_pos hp hb).ne'] at h
  exact h

theorem beta_integrable (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^(p-1) * (1-t)^(b-1)) (Ioo 0 1) :=
  Integrable.of_integral_ne_zero (by rw [beta_mass hp hb]; exact (beta_pos hp hb).ne')

/-- `lem:cal`. The first moment is p/(p+b) times the mass. -/
theorem beta_moment (hp : 0 < p) (hb : 0 < b) :
    (∫ t in Ioo (0:ℝ) 1, t^(p-1) * (1-t)^(b-1) * t) =
      p/(p+b) * (Real.Gamma p * Real.Gamma b / Real.Gamma (p+b)) := by
  have h : (∫ t in Ioo (0:ℝ) 1, t^(p-1) * (1-t)^(b-1) * t) =
      ∫ t in Ioo (0:ℝ) 1, t^(p+1-1) * (1-t)^(b-1) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [show p + 1 - 1 = p - 1 + 1 by ring,Real.rpow_add_one ht.1.ne']
    ring
  rw [h,beta_mass (add_pos hp zero_lt_one) hb,Real.Gamma_add_one hp.ne',
    add_right_comm p 1 b,Real.Gamma_add_one (add_pos hp hb).ne',div_mul_div_comm]
  ring

end CLRT.Laplace
