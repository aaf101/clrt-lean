module

public import CLRT.ChiExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.Scale

/-- Finiteness of every chi-square moment, from the exponential envelope. -/
theorem chi_power_integrable (k m : ℕ) :
    Integrable (fun x : ℝ => x^m) (chiSqLaw k) := by
  have hp : Integrable (fun x : ℝ => Real.exp (1/4*x)) (chiSqLaw k) := by
    simpa only [one_div, inv_mul_eq_div] using chi_exp_integrable k
  have hn : Integrable (fun x : ℝ => Real.exp (-(1/4)*x)) (chiSqLaw k) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [chiSqLaw_nonneg k] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    linarith
  apply (integrable_pow_abs_of_integrable_exp_mul (X := fun x => x)
    (by norm_num : (1:ℝ)/4 ≠ 0) hp hn m).congr
  filter_upwards [chiSqLaw_nonneg k] with x hx
  simp [abs_of_nonneg hx]

theorem chi_id_integrable (k : ℕ) : Integrable (fun x : ℝ => x) (chiSqLaw k) := by
  simpa only [pow_one] using chi_power_integrable k 1

private theorem chi_mean_one : (∫ x, x ∂chiSqLaw 1) = 1 := by
  rw [chiSqLaw_one,integral_map (by fun_prop) (by fun_prop)]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at hv
  simpa using hv

/-- The first moment sets the coefficient in the expansion of the cutoff. -/
theorem chi_mean (n : ℕ) : (∫ x, x ∂chiSqLaw (n+1)) = (n:ℝ)+1 := by
  induction n with
  | zero => simpa using chi_mean_one
  | succ n ih =>
    rw [chiSqLaw_add (n+1),integral_map (by fun_prop) (by fun_prop),
      integral_add ((chi_id_integrable 1).comp_fst _) ((chi_id_integrable (n+1)).comp_snd _),
      integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun x : ℝ => x),
      probReal_univ,probReal_univ,one_smul,one_smul,chi_mean_one,ih]
    push_cast
    ring

end CLRT.Scale

