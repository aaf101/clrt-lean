module

public import CLRT.ChiScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory
namespace CLRT.Upper
open Conditional (gaussian)

/-- `sec:logproof`. Exact exponential moment of a central Gaussian
column at every exponent below the integrability threshold. -/
theorem central_moment (k : ℕ) {γ : ℝ} (hγ : γ < 1) :
    (∫ t : Fin k → ℝ, Real.exp (γ * colSq t / 2) ∂gaussian 0) =
      (Real.sqrt (1 - γ))⁻¹ ^ k := by
  let a := (Real.sqrt (1-γ))⁻¹
  have hp := sub_pos.mpr hγ
  have ha : 0 < a := by unfold a; positivity
  have he (x : ℝ) : (1-a^2)*x/2 + γ*(a^2*x)/2 = 0 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  have hc : Measurable (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have hf : Measurable (fun x : ℝ => Real.exp (γ*x/2)) := by fun_prop
  rw [← integral_map_of_stronglyMeasurable hc hf.stronglyMeasurable]
  change (∫ x, Real.exp (γ*x/2) ∂chiSqLaw k) = a^k
  rw [chi_scale k ha hf]
  simp only [mul_assoc (a^k),← Real.exp_add,he,Real.exp_zero,mul_one,
    integral_const,probReal_univ,one_smul]

/-- `sec:logproof`. Integrability follows from the strictly positive
value of the moment. -/
theorem central_integrable (k : ℕ) {γ : ℝ} (hγ : γ < 1) :
    Integrable (fun t : Fin k → ℝ => Real.exp (γ * colSq t / 2)) (gaussian 0) := by
  by_contra h
  have he := central_moment k hγ
  rw [integral_undef h] at he
  have hp := sub_pos.mpr hγ
  exact (show 0 < (Real.sqrt (1-γ))⁻¹ ^ k by positivity).ne he

end CLRT.Upper
