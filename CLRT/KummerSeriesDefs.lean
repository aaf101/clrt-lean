module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kummer series with second parameter one half

The coefficient convention in `lem:angular` includes the factorial.
The recurrence remains valid when the numerator terminates.
-/

@[expose] public section
noncomputable section

namespace CLRT.Kummer

/-- Taylor coefficient in the argument of the Kummer function of `lem:angular`. -/
def coeff (s : ℂ) (j : ℕ) : ℂ :=
  (ascPochhammer ℂ j).eval s / ((ascPochhammer ℂ j).eval (1/2) * (j.factorial : ℂ))

/-- The Kummer function used in `lem:angular`. -/
def M (s x : ℂ) : ℂ := ∑' j, coeff s j * x^j

theorem coeff_zero (s : ℂ) : coeff s 0 = 1 := by
  simp [coeff]

theorem M_zero (s : ℂ) : M s 0 = 1 := by
  unfold M
  rw [tsum_eq_single 0]
  · simp [coeff_zero]
  · intro j hj
    simp [zero_pow hj]

theorem half_ne_zero (j : ℕ) : (j:ℂ)+1/2 ≠ 0 := by
  have hp : (j:ℝ) + 1/2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  simpa using (Complex.ofReal_ne_zero.mpr hp)

theorem pochhammer_half_ne_zero (j : ℕ) : (ascPochhammer ℂ j).eval (1/2) ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval,add_comm (1/2:ℂ)]
    exact mul_ne_zero ih (half_ne_zero j)

/-- `lem:angular`. Coefficient identity for the Kummer equation. -/
theorem coeff_succ (s : ℂ) (j : ℕ) :
    coeff s (j+1) * ((j:ℂ)+1) * ((j:ℂ)+1/2) = coeff s j * (s+j) := by
  have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hs : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h₁ := half_ne_zero j
  have h₂ := pochhammer_half_ne_zero j
  rw [coeff,coeff,ascPochhammer_succ_eval,ascPochhammer_succ_eval,add_comm (1/2:ℂ),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  generalize hd : (j:ℂ)+1/2 = d at h₁ ⊢
  field_simp

end CLRT.Kummer
