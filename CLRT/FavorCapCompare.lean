module

public import CLRT.FavorCapScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with concentrated exponentials for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open DirectionUpper

variable {B τ : ℝ} {u v : Fin (n+2) → ℝ}

private theorem dist_sq (hu : colSq u = 1) (hv : colSq v = 1) :
    colSq (v-u) = 2*gap u v := by
  have he : v-u = fitColumn v u 1 (-1) := by ext; simp [fitColumn,sub_eq_add_neg]
  rw [he,fitColumn_sq,hu,hv,gap]
  ring

private theorem angular_dist (hu : colSq u = 1) (hv : colSq v = 1) (ht : t^2 ≤ 2*B) :
    (t*√(colSq (v-u)))^2 ≤ 4*(B*gap u v) := by
  have h₁ := gap_nonneg hu hv
  rw [dist_sq hu hv,mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht h₁]

private theorem poly_bound (hτ : 0 < τ) (hy : 0 ≤ y) (hx : x^2 ≤ 4*y) :
    (1+x)^6 ≤ (2+48/τ)^3*exp (τ/2*y) := by
  let w := τ/6*y
  have hw : 0 ≤ w := by unfold w; positivity
  have h₀ : 8*y = (48/τ)*w := by unfold w;field_simp;ring
  have h₁ : 1 ≤ exp w := Real.one_le_exp_iff.mpr hw
  have h₂ : w ≤ exp w := by linarith [Real.add_one_le_exp w]
  have h₃ : (1+x)^2 ≤ (2+48/τ)*exp w := by
    linarith only [h₁,h₀,hx,sq_nonneg (x-1),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 48/τ by positivity)]
  have he : exp (τ/2*y) = exp w^3 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    unfold w;push_cast;ring
  rw [he,← mul_pow,show 6 = 2*3 by norm_num,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h₃ 3

theorem P_tilt (n : ℕ) {u v : Fin (n+2) → ℝ} (hτ : 0 < τ) (ht : 2 ≤ t)
    (hB : t^2 ≤ 2*B) (hu : colSq u = 1) (hv : colSq v = 1) :
    tilt u (τ*B) v * P n t (v 0) ≤
      (8*(2+48/τ)^3*P n t (u 0)) * tilt u (τ/2*B) v := by
  have h₀ : 0 ≤ B := by nlinarith
  have h₁ := poly_bound hτ (mul_nonneg h₀ (gap_nonneg hu hv)) (angular_dist hu hv hB)
  have h₂ := P_compare n ht hv hu
  have hp := (P_mem n ht (first_mem hu)).1
  refine le_trans (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8)) hp.le)) (Real.exp_pos _).le) ?_
  unfold tilt
  rw [show -(τ/2*B)*gap u v = -(τ*B)*gap u v+τ/2*(B*gap u v) by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem P_cap (n : ℕ) {u v : Fin (n+2) → ℝ} (ht : 2 ≤ t)
    (hB : t^2 ≤ 2*B) (hu : colSq u = 1) (hv : colSq v = 1)
    (hx : B*gap u v ≤ 1) : P n t (u 0)/5832 ≤ P n t (v 0) := by
  have h := angular_dist hu hv hB
  have h₁ : t*√(colSq (u-v)) ≤ 2 := by
    rw [show colSq (u-v) = colSq (v-u) by simp only [colSq,Pi.sub_apply,sub_sq_comm]]
    nlinarith
  have hp : 0 < t := by linarith
  have h₂ : (1+t*√(colSq (u-v)))^6 ≤ 3^6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 6
  rw [div_le_iff₀' (by norm_num : (0:ℝ)<5832)]
  exact (P_compare n ht hu hv).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₂]) (P_mem n ht (first_mem hv)).1.le)

end CLRT.Favor
