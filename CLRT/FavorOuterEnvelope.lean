module

public import CLRT.FavorField
public import CLRT.ReserveShellBound
public import CLRT.Fisher
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise loss bounds for the directional test in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor.Outer
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open Conditional Reserve.Shell

variable {c C z L D : ℝ} {u : Fin (n+2) → ℝ}

def cost (c C z : ℝ) := 162*C*z + (C+2*c*z)*exp (4*(3*C+4)^2)

theorem cost_pos (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) : 0 < cost c C z := by
  unfold cost; positivity

private theorem sinh_bound {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ 2*x*cosh x := by
  rw [sinh_eq,cosh_eq]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*x))) (exp_pos x).le
  rw [← exp_add,show -(2*x) + x = -x by ring] at h
  linarith only [h,mul_nonneg hx (exp_pos (-x)).le]

theorem amplitude_le (ha : 0 < a) (hz : 0 < z) :
    a*sinh (a*z) ≤ 2*z*a^2*cosh (a*z) := by
  refine le_trans (mul_le_mul_of_nonneg_left (sinh_bound (mul_pos ha hz).le) ha.le) ?_
  exact le_of_eq (by ring)

theorem inside (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) (ha : 0 < a) (hb : 0 ≤ b)
    (ht : 2 ≤ t) (ht' : b/2 ≤ t) :
    a*sinh (a*z) * (C/t^4) ≤ cost c C z * shape a b z := by
  have hp := cosh_pos (a*z)
  have hi : 0 < t := by linarith
  have hm : (1+b)^4 ≤ 81*t^4 :=
    (pow_le_pow_left₀ (by positivity) (show 1+b ≤ 3*t by linarith) 4).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (amplitude_le ha hz)
    (show 0 ≤ C/t^4 by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity : 0 ≤ (C+2*c*z)*exp (4*(3*C+4)^2)))
      (shape_pos ha hb z).le)
  unfold shape
  field_simp
  linarith only [hm]

private theorem quad_exp (hC : 0 < C) (hb : 0 ≤ b) (hab : a ≤ 3*b) (hy : b^2/4 ≤ y) :
    exp (C*a) * (1+b)^4 ≤ exp (4*(3*C+4)^2) * exp (y/4) := by
  have he := pow_le_pow_left₀ (show 0 ≤ b+1 by positivity) (add_one_le_exp b) 4
  rw [add_comm b 1,← exp_natCast_mul] at he
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hy,mul_le_mul_of_nonneg_left hab hC.le,sq_nonneg (b-8*(3*C+4))]

theorem outside (hc : 0 < c) (hC : 0 < C) (hz : 0 < z) (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a ≤ 3*b) (hy : b^2/4 ≤ y) (hD : D ≤ 2*c*z*a^2*cosh (a*z)) :
    D+C*a^2*exp (C*a) ≤ cost c C z * shape a b z * exp (y/4) := by
  have hp := cosh_pos (a*z)
  have he := one_le_exp_iff.mpr (mul_pos hC ha).le
  have he' := one_le_cosh (a*z)
  calc
    _ ≤ (2*c*z*a^2*cosh (a*z))*exp (C*a) + (C*a^2*exp (C*a))*cosh (a*z) :=
      add_le_add (hD.trans (le_mul_of_one_le_right (by positivity) he))
        (le_mul_of_one_le_right (by positivity) he')
    _ = (C+2*c*z)*(exp (C*a)*(1+b)^4)*shape a b z := by
      unfold shape;field_simp;ring
    _ ≤ (C+2*c*z)*(exp (4*(3*C+4)^2)*exp (y/4))*shape a b z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (quad_exp hC hb hab hy) (by positivity)) (shape_pos ha hb z).le
    _ ≤ _ := by
      rw [← mul_assoc,mul_right_comm _ (exp (y/4))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (shape_pos ha hb z).le) (exp_pos _).le

end CLRT.Favor.Outer
