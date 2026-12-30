module

public import CLRT.AngularEndpointDerivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial majorants for the upper endpoint terms in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric Finset

namespace CLRT.Kummer

/-- Denominator bound for both the interior and endpoint terms. -/
theorem half_pochhammer_lower (j : ℕ) :
    (j.factorial:ℝ) / 2^j ≤ ‖(ascPochhammer ℂ j).eval (1/2)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, norm_mul]
    have h : ((j:ℝ)+1)/2 ≤ ‖(1/2:ℂ) + j‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine le_trans ?_ (mul_le_mul ih h (by positivity) (norm_nonneg _))
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    exact le_of_eq (by ring)

private theorem fac_pair {i j : ℕ} (h : i ≤ j) :
    (i.factorial:ℝ) * (j-i).factorial ≤ j.factorial := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos j) (Nat.factorial_mul_factorial_dvd_factorial h)

private theorem order_split {i j : ℕ} (hi : i ≤ j) {Y : ℝ} (hY : 0 ≤ Y) :
    Y^j / (j.factorial:ℝ) ≤ Real.exp Y * (Y^i / i.factorial) := by
  calc
    _ ≤ Y^j / ((i.factorial:ℝ) * (j-i).factorial) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (fac_pair hi)
    _ = (Y^(j-i)/(j-i).factorial) * (Y^i/i.factorial) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi, pow_add, Nat.add_sub_cancel]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp Y hY _) (by positivity)

private theorem reduce_factorial {i j h : ℕ} (hi : i ≤ j) (hh : h ≤ j-i)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X^i * Y^j * h.factorial) /
      ‖(ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ)‖ ≤
        ((2*Y)^j / j.factorial) * (X^i / i.factorial) := by
  have hf : (h.factorial:ℝ) ≤ (j-i).factorial := by exact_mod_cast Nat.factorial_le hh
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (X^i * Y^j * h.factorial) / (j.factorial / 2^j * (j.factorial:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (half_pochhammer_lower j) (by positivity))
    _ = ((2*Y)^j / j.factorial) * (X^i / i.factorial) *
        ((i.factorial * (h.factorial:ℝ)) / j.factorial) := by
      rw [mul_pow]
      field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      exact (div_le_one (by positivity : (0:ℝ) < j.factorial)).mpr
        ((mul_le_mul_of_nonneg_left hf (by positivity)).trans (fac_pair hi))

private theorem square_factorial {i j h : ℕ} (hi : i ≤ j) (hh : h ≤ j-i)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X^i * Y^j * h.factorial) /
      ‖(ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ)‖ ≤
        ((1/2:ℝ)^j * Real.exp (4*Y)) *
          (Real.sqrt (4*Y*X)^i / i.factorial)^2 := by
  refine (reduce_factorial hi hh hX hY).trans ?_
  rw [show 2*Y = (1/2:ℝ)*(4*Y) by ring, mul_pow, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (order_split hi (show 0 ≤ 4*Y by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow _ _ 2, ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
  ring

private theorem partial_square {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (∑ i ∈ range j, (x^i / i.factorial)^2) ≤ Real.exp (2*x) := by
  rw [two_mul, Real.exp_add]
  calc
    _ ≤ ∑ i ∈ range j, Real.exp x * (x^i / i.factorial) := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp x hx i) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) (Real.exp_pos _).le

/-- `lem:angular`. A geometric majorant in the exterior summation
index j and square-root exponential growth in the frequency X. -/
theorem endpoint_scalar {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (j : ℕ) :
    (∑ i ∈ range j, (X^i * Y^j * (j-i-1).factorial) /
        ‖(ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ)‖) ≤
      ((1/2:ℝ)^j * Real.exp (4*Y)) * Real.exp (2*Real.sqrt (4*Y*X)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_square (Real.sqrt_nonneg _) j)
    (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun _ hi =>
    square_factorial (mem_range.mp hi).le (Nat.sub_le _ _) hX hY

end CLRT.Kummer
