module

public import CLRT.FavorFieldCompare
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preferred-direction rates for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

private theorem P_zero_axis (ht : 2 ≤ t) : P 0 t 1 = 1/t^2+1/t := by
  have ht' : 0 < t := by linarith
  have hw : width t 1 = 1/t^2 := by simp [width,scale]
  have hj : √(1/t^2) = 1/t := by rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq ht'.le]
  rw [P,hw,hj,scale]
  field_simp

private theorem P_one_axis (ht : 2 ≤ t) :
    P 1 t 1 = 1/(3+2*log t)^2+1/(3+2*log t) := by
  have ht' : 0 < t := by linarith
  have hw : width t 1 = 1/t^2 := by simp [width,scale]
  have hr : ridge t 1 = 3+2*log t := by
    rw [ridge,hw,Real.log_div one_ne_zero (by positivity),log_one,log_pow]
    push_cast
    ring
  have hp : 0 < 3+2*log t := hr ▸ zero_lt_one.trans_le
    (ridge_ge ht (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num))
  rw [P,hr,hw,scale]
  field_simp

/-- Uniform constants in the three preferred-direction rates. -/
theorem P_axis (n : ℕ) (ht : 2 ≤ t) (hl : 1 ≤ Real.log t) :
    P n t 1 ∈ Icc (axisRate n t/5) (2*axisRate n t) := by
  have ht' : 0 < t := by linarith
  rcases n with _|_|n
  · rw [P_zero_axis ht,axisRate,ite_eq_left rfl]
    have hu := one_div_le_one_div_of_le ht' (show t ≤ t^2 by nlinarith)
    constructor <;> linarith [show 0 < 1/t^2 by positivity]
  · rw [P_one_axis ht,axisRate,ite_eq_right (by decide),ite_eq_left rfl]
    have hl' := zero_lt_one.trans_le hl
    have h₁ : 1/(5*log t) ≤ 1/(3+2*log t) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h₂ : 1/(3+2*log t) ≤ 1/log t :=
      one_div_le_one_div_of_le hl' (by linarith)
    have h₃ : 1/(3+2*log t)^2 ≤ 1/(3+2*log t) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    constructor
    · rw [show 1/log t/5=1/(5*log t) by ring]
      linarith [show 0 < 1/(3+2*log t)^2 by positivity]
    · linarith
  · have hs := (scale_mem ht).1
    simp only [P,width,one_pow,sub_self,zero_add,div_self hs.ne',axisRate]
    simp
    norm_num

end CLRT.Favor
