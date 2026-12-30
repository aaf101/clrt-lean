module
public import CLRT.OracleAngularLimitDefs
public import CLRT.OracleProjection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Gaussian second moment used in the comparison conditional on q. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CLRT.GivenQ
open Conditional (gaussian)
open Oracle (lineUnit lineUnit_unit projection_law)

private theorem scalar (a b : ℝ) :
    (∫ x, (a+b*x)^2 ∂gaussianReal 0 1) = a^2+b^2 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at hv
  have hh : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by simpa using hv
  have hi : Integrable (fun x => x^2) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hh]; exact one_ne_zero)
  have hx : Integrable (fun x => x) (gaussianReal 0 1) := by
    apply (hi.add (integrable_const (1:ℝ))).mono' (by fun_prop)
    apply ae_of_all
    intro x
    change ‖x‖ ≤ x^2 + 1
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
  simp_rw [show ∀ x : ℝ, (a+b*x)^2 = a^2 + 2*a*b*x + b^2*x^2 by intro x; ring]
  have hu : Integrable (fun x => a^2 + 2*a*b*x) (gaussianReal 0 1) :=
    (integrable_const _).add (hx.const_mul _)
  rw [integral_add hu (hi.const_mul _),
    integral_add (integrable_const _) (hx.const_mul _),integral_const_mul,integral_const_mul,
    integral_id_gaussianReal,hh]
  simp

theorem moment {k : ℕ} (S : Fin k → ℝ) (a b : ℝ) :
    (∫ u, (a + b * colDot u S)^2 ∂gaussian 0) = a^2 + b^2 * colSq S := by
  rcases (show 0 ≤ colSq S from Finset.sum_nonneg (fun _ _ => sq_nonneg _)).eq_or_lt with h|h
  · simp [(colSq_eq_zero S).mp h.symm,colDot,colSq]
  have he (u : Fin k → ℝ) :
      b * colDot u S = b * Real.sqrt (colSq S) * colDot (lineUnit S) u := by
    rw [mul_assoc]
    congr 1
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne',one_mul,mul_comm]
  have hl := projection_law _ (lineUnit_unit S h) 0
  rw [show colDot (lineUnit S) 0 = 0 by simp [colDot]] at hl
  have hs := scalar a (b*Real.sqrt (colSq S))
  have hm : Measurable (colDot (lineUnit S)) := by unfold colDot; fun_prop
  rw [← hl,integral_map hm.aemeasurable (by fun_prop),
    mul_pow,Real.sq_sqrt h.le] at hs
  simp_rw [he]
  exact hs

end CLRT.GivenQ

