module

public import CLRT.FavorFieldDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative and divergence for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

private def dg : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => (1+x^2/width t x)/(t*√(width t x))
  | 1, t, x => (1+2*x^2/width t x-2*x^2/(width t x*ridge t x))/(t*width t x*ridge t x)
  | _+2, t, x => (1+2*x^2/width t x)/(t*width t x)

private theorem g_deriv (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (g n t) (dg n t x) x := by
  have hi := hasDerivAt_id' x
  have hw : HasDerivAt (width t) (-2*x) x := by
    convert (((hi.fun_pow 2).const_sub 1).add_const (scale t)) using 1
    · rfl
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring
  have hp := width_pos ht hx
  have hr := zero_lt_one.trans_le (ridge_ge ht hx)
  have ht' : 0 < t := by linarith
  rcases n with _|_|n
  · have hd := (hw.sqrt hp.ne').const_mul t
    have hq := hi.div hd (by positivity)
    convert hq using 1
    · rfl
    unfold dg
    field_simp
    nlinarith only [sq_sqrt hp.le]
  · have hh : HasDerivAt (ridge t) (-(-2*x/width t x)) x := (hw.log hp.ne').const_sub 3
    have hd := (hw.const_mul t).mul hh
    have hq := hi.div hd (by simp only [Pi.mul_apply]; positivity)
    convert hq using 1
    · rfl
    simp only [dg,Pi.mul_apply]
    field_simp;ring
  · have hq := hi.div (hw.const_mul t) (by positivity)
    convert hq using 1
    · rfl
    unfold dg
    field_simp;ring

theorem g_diff (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    DifferentiableAt ℝ (g n t) x :=
  (g_deriv n ht hx).differentiableAt

theorem g_contDeriv (n : ℕ) (ht : 2 ≤ t) :
    ContinuousOn (deriv (g n t)) (Icc (-1:ℝ) 1) := by
  refine ContinuousOn.congr (f := dg n t) ?_ (fun x hx => (g_deriv n ht hx).deriv)
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have ht' : 0 < t := by linarith
  have hp := width_pos ht hx
  have hr := zero_lt_one.trans_le (ridge_ge ht hx)
  have hw : ContinuousAt (width t) x := by unfold width; fun_prop
  have hh : ContinuousAt (ridge t) x := continuousAt_const.sub (hw.log hp.ne')
  rcases n with _|_|n <;> change ContinuousAt (fun u => dg _ t u) x <;>
    simp only [dg] <;> fun_prop (disch := positivity)


theorem negDiv_zero (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t * negDiv 0 (g 0 t) x =
      x^2*scale t / (width t x * √(width t x)) - (1-x^2)/√(width t x) := by
  have hp := width_pos ht hx
  have ht' : 0 < t := by linarith
  rw [negDiv,(g_deriv 0 ht hx).deriv]
  simp only [Nat.cast_zero,zero_add,g,dg]
  field_simp
  unfold width
  ring

theorem negDiv_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t * negDiv 1 (g 1 t) x =
      2*x^2*scale t/(width t x^2*ridge t x) +
        2*x^2*(1-x^2)/(width t x^2*ridge t x^2) - (1-x^2)/(width t x*ridge t x) := by
  have hp := width_pos ht hx
  have hr := zero_lt_one.trans_le (ridge_ge ht hx)
  have ht' : 0 < t := by linarith
  rw [negDiv,(g_deriv 1 ht hx).deriv]
  simp only [Nat.cast_one,g,dg]
  field_simp
  unfold width
  ring

theorem negDiv_high (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t * negDiv (n+2) (g (n+2) t) x =
      ((n:ℝ)+1)*x^2/width t x + 2*x^2*scale t/(width t x)^2 - (1-x^2)/width t x := by
  have hp := width_pos ht hx
  have ht' : 0 < t := by linarith
  rw [negDiv,(g_deriv (n+2) ht hx).deriv]
  simp only [Nat.cast_add,Nat.cast_ofNat,g,dg]
  field_simp
  unfold width
  ring

end CLRT.Favor
