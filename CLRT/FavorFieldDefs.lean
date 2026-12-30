module

public import CLRT.FavorDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regularized scalar profiles for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

def scale (t : ℝ) := 1/t^2

def width (t x : ℝ) := (1-x^2)+scale t

def ridge (t x : ℝ) := 3 - Real.log (width t x)

/-- Scalar multiplier of the tangent gradient of the first coordinate.
The two low-dimensional cases use the regularized square root and log. -/
def g : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => x / (t * √(width t x))
  | 1, t, x => x / (t * width t x * ridge t x)
  | _+2, t, x => x / (t * width t x)

/-- The envelope controls both the size and negative divergence of the field. -/
def P : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => scale t * (1+scale t/(width t x * √(width t x)))
  | 1, t, x => scale t * (1/(width t x*ridge t x^2)+scale t/(width t x^2*ridge t x))
  | _+2, t, x => scale t / width t x

def axisRate (n : ℕ) (t : ℝ) :=
  if n = 0 then 1/t else if n = 1 then 1/Real.log t else 1

theorem scale_mem (ht : 2 ≤ t) : scale t ∈ Ioc (0:ℝ) 1 := by
  have hp : 0 < t := by linarith
  exact ⟨by unfold scale; positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by nlinarith) |>.trans_eq (by norm_num)⟩

theorem sq_le (hx : x ∈ Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1,hx.2]

theorem width_ge (t : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : scale t ≤ width t x :=
  le_add_of_nonneg_left (sub_nonneg.mpr (sq_le hx))

theorem width_pos (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) : 0 < width t x :=
  (scale_mem ht).1.trans_le (width_ge _ hx)

theorem ridge_ge (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) : 1 ≤ ridge t x := by
  have hlog := Real.log_le_sub_one_of_pos (width_pos ht hx)
  unfold ridge
  have hw : width t x ≤ 2 := by unfold width; linarith [(scale_mem ht).2,sq_nonneg x]
  linarith

theorem g_measurable (n : ℕ) : Measurable (Function.uncurry (g n)) := by
  change Measurable (fun p : ℝ × ℝ => g n p.1 p.2)
  rcases n with _|_|n <;> simp only [g,ridge,width,scale] <;> fun_prop

theorem P_measurable (n : ℕ) : Measurable (Function.uncurry (P n)) := by
  change Measurable (fun p : ℝ × ℝ => P n p.1 p.2)
  rcases n with _|_|n <;> simp only [P,ridge,width,scale] <;> fun_prop

theorem g_odd (n : ℕ) (t x : ℝ) : g n t (-x) = -g n t x := by
  rcases n with _|_|n <;> simp [g,width,ridge,neg_div]

theorem P_even (n : ℕ) (t x : ℝ) : P n t (-x) = P n t x := by
  rcases n with _|_|n <;> simp [P,width,ridge]

end CLRT.Favor
