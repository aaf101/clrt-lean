module

public import CLRT.PlugSingleScale
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Topology Filter
namespace CLRT.PlugOne
open Conditional (gaussian)
variable {n k : ℕ} {a t h c σ : ℝ}

private theorem twisted_power (u v : Fin k → ℝ) (hu : colSq u = 1)
    (τ : Test (Columns k)) (a : ℝ) :
    power (law u v) τ (a,1) = exp (-(a^2)/2) *
      ∫ p, exp (a * colDot u p.1) * τ.reject p ∂columnsLaw 0 v := by
  have he : Integrable (fun p => exp (colDot (a • u) p.1)) (columnsLaw 0 v) :=
    (integrable_exp_dot (a • u)).comp_fst (gaussian v)
  have hm : Measurable (fun S => ∫ T, τ.reject (S,T) ∂gaussian v) :=
    τ.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hd (S : Fin k → ℝ) : a * colDot u S = colDot (a • u) S := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  have hx (p : Columns k) :
      exp (a * colDot u p.1) * τ.reject p = τ.reject p * exp (colDot (a • u) p.1) := by
    rw [hd,mul_comm]
  simp_rw [power,law_one,hx]
  unfold columnsLaw
  rw [integral_prod _ (τ.integrable _),column_tilt _ hm,colSq_smul,hu,mul_one,
    integral_prod _ (τ.mul_integrable he)]
  simp only [integral_mul_const]

theorem exp_proj_integrable (u v : Fin k → ℝ) (a : ℝ) :
    Integrable (fun p => exp (a * colDot u p.1)) (columnsLaw 0 v) := by
  simpa only [columnsLaw,colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using
    (integrable_exp_dot (a • u)).comp_fst (gaussian v)

theorem lr_integrable (u v : Fin k → ℝ) (h : ℝ) :
    Integrable (fun p => LR h 1 (colDot u p.1)) (columnsLaw 0 v) := by
  simpa only [LR,one_pow,mul_one,div_one,cosh_eq,neg_mul,Pi.add_apply] using
    (((exp_proj_integrable u v h).add (exp_proj_integrable u v (-h))).div_const 2).const_mul
      (exp (-(h^2)/2))

theorem cutoff_integrable (v : Fin k → ℝ) (h c : ℝ) :
    Integrable (fun p => LR h 1 (c * sqrt (colSq p.1))) (columnsLaw 0 v) := by
  have hi := (Upper.central_integrable k (show (1:ℝ)/2 < 1 by norm_num)).comp_fst
    (gaussian v)
  refine (hi.const_mul (exp (-(h^2)/2) * exp ((h*c)^2))).mono'
    (by unfold LR colSq; fun_prop) ?_
  refine ae_of_all _ fun p => ?_
  simp only [LR,one_pow,mul_one,div_one,norm_eq_abs,
    abs_of_pos (mul_pos (exp_pos _) (cosh_pos _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← exp_add,cosh_eq]
  have hs : sqrt (colSq p.1)^2 = colSq p.1 :=
    sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp : h * (c * sqrt (colSq p.1)) ≤ (h*c)^2 + 1/2 * colSq p.1/2 := by
    nlinarith only [hs,sq_nonneg (h*c - sqrt (colSq p.1)/2)]
  have hn : -(h * (c * sqrt (colSq p.1))) ≤ (h*c)^2 + 1/2 * colSq p.1/2 := by
    nlinarith only [hs,sq_nonneg (h*c + sqrt (colSq p.1)/2)]
  linarith only [exp_le_exp.mpr hp,exp_le_exp.mpr hn]

/-- The equal mixture of opposite shifts in the first column at unit
scale has the stated cosh likelihood ratio. No parity is imposed on τ. -/
theorem mixture_power (u v : Fin k → ℝ) (hu : colSq u = 1)
    (τ : Test (Columns k)) (h : ℝ) :
    (power (law u v) τ (h,1) + power (law u v) τ (-h,1))/2 =
      ∫ p, LR h 1 (colDot u p.1) * τ.reject p ∂columnsLaw 0 v := by
  have hi (a : ℝ) :
      Integrable (fun p => exp (a*colDot u p.1) * τ.reject p) (columnsLaw 0 v) :=
    (τ.mul_integrable (exp_proj_integrable u v a)).congr (ae_of_all _ fun _ => mul_comm _ _)
  have he (p : Columns k) :
      LR h 1 (colDot u p.1) * τ.reject p = exp (-(h^2)/2) *
        ((exp (h*colDot u p.1) * τ.reject p + exp (-h*colDot u p.1) * τ.reject p)/2) := by
    simp only [LR,one_pow,mul_one,div_one,cosh_eq,neg_mul]
    ring
  simp_rw [twisted_power u v hu τ,he]
  rw [integral_const_mul,integral_div,integral_add (hi _) (hi _),neg_sq]
  ring

theorem mixture_gain (u v : Fin k → ℝ) (hu : colSq u = 1) {φ ψ : Test (Columns k)}
    (hp : power (law u v) φ (h,1) ≤ power (law u v) ψ (h,1))
    (hn : power (law u v) φ (-h,1) ≤ power (law u v) ψ (-h,1)) :
    (∫ p, LR h 1 (colDot u p.1) * (φ.reject p - ψ.reject p) ∂columnsLaw 0 v) ≤ 0 := by
  have hi (τ : Test (Columns k)) :
      Integrable (fun p => LR h 1 (colDot u p.1) * τ.reject p) (columnsLaw 0 v) :=
    (τ.mul_integrable (lr_integrable u v h)).congr (ae_of_all _ fun _ => mul_comm _ _)
  simp only [mul_sub,integral_sub (hi φ) (hi ψ),← mixture_power u v hu]
  linarith

end CLRT.PlugOne

