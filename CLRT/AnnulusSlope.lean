module
public import CLRT.AnnulusReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Global monotonicity and quantitative increase on the smaller annulus.
The slope inequality is stated for finite differences even at y = 0. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
variable {f : ℝ → ℝ} {a t y d r : ℝ}

theorem monotone_Q (hf : RadialWeight f) (t : ℝ) (hd : 0 ≤ d) :
    MonotoneOn (fun y => reduced (n := n) (quadratic f) t y d) (Ici 0) := by
  intro y hy r hr h
  obtain ⟨hi,he⟩ := formula_Q (n := n) hf t hy hd
  obtain ⟨hi',he'⟩ := formula_Q (n := n) hf t hr hd
  dsimp only
  rw [he,he']
  refine integral_mono hi hi' fun Z => ?_
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (add_le_add_left (mul_le_mul_of_nonneg_left h
      (sq_nonneg _)) _) _) (hf.nonneg _ (sqrt_nonneg _))

theorem kernelL_gap (hf : RadialWeight f) (V : Fin (n+2) → ℝ) (a d : ℝ)
    (hy : 0 ≤ y) (h : y ≤ r) :
    exp (-a^2/2) * f (strength V) * ((a*V 0 / strength V)^2 * (r-y)/2) ≤
      kernelL a f r d V - kernelL a f y d V := by
  let A := a * V 0 / strength V
  have ha (x : ℝ) : a * √x * V 0 / strength V = A * √x := by unfold A; ring
  have he := Fisher.cosh_square_gap (A * √r) (A * √y) (by
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (abs_nonneg _))
  rw [mul_pow,mul_pow,sq_sqrt hy,sq_sqrt (hy.trans h),←mul_sub] at he
  have hf' := hf.nonneg (strength V) (sqrt_nonneg _)
  rw [kernelL,kernelL,ha y,ha r,←sub_mul,←mul_sub]
  have h₁ := mul_le_mul_of_nonneg_left he (mul_nonneg (exp_pos (-a^2/2)).le hf')
  have h₂ : 0 ≤ A^2*(r-y)/2 := by have := sub_nonneg.mpr h; positivity
  exact h₁.trans (le_mul_of_one_le_right
    ((mul_nonneg (mul_nonneg (exp_pos _).le hf') h₂).trans h₁) (one_le_cosh _))

private theorem gap_nonnegative (hf : RadialWeight f) (V : Fin (n+2) → ℝ) (a d : ℝ)
    (hy : 0 ≤ y) (h : y ≤ r) : kernelL a f y d V ≤ kernelL a f r d V := by
  have hf' := hf.nonneg (strength V) (sqrt_nonneg _)
  have h' := sub_nonneg.mpr h
  exact sub_nonneg.mp (le_trans (by positivity) (kernelL_gap hf V a d hy h))

theorem monotone_L (hf : RadialWeight f) (a t d : ℝ) :
    MonotoneOn (fun y => reduced (n := n) (tilted a f) t y d) (Ici 0) := by
  intro y hy r _ h
  obtain ⟨hi,he⟩ := formula_L (n := n) hf a t y d
  obtain ⟨hi',he'⟩ := formula_L (n := n) hf a t r d
  dsimp only
  rw [he,he']
  exact integral_mono hi hi' fun Z => gap_nonnegative hf _ a d hy h

end CLRT.Annulus
