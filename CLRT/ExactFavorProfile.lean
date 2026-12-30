module

import all CLRT.ExactFavorBounds
public import CLRT.ExactFavorBounds
public import CLRT.FavorCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Auxiliary envelope comparison for the tangent fields in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

theorem G_diff (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    DifferentiableAt ℝ (G n t) x := (G_smooth n ht hx).differentiableAt (by simp)


theorem G_contDeriv (n : ℕ) (ht : 2 ≤ t) :
    ContinuousOn (deriv (G n t)) (Icc (-1:ℝ) 1) := by
  intro x hx
  exact ((G_smooth n ht hx).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt


theorem profile_div (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t*P n t x - (2*(n:ℝ)+32)/t ≤ 2*negDiv n (G n t) x := by
  have hp : 0 < t := by linarith
  have hb : P n t x ≤ envelope n t x := by
    rcases n with _|_|n
    · exact le_rfl
    · exact (le_add_of_nonneg_left (scale_mem ht).1.le).trans (compare_one ht hx).1
    · exact le_rfl
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  have he := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  rcases n with _|_|n
  · push_cast; linarith only [div_zero ht hx,he]
  · push_cast; linarith only [div_one ht hx,he]
  · have hv := mul_le_mul_of_nonneg_left (div_high n ht hx).2 hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hv
    have hq := (envelope_mem (n+2) ht hx).1
    push_cast
    linarith only [he,hv,mul_nonneg (sq_nonneg t) hq.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mul_nonneg (sq_nonneg t) hq.le)]

theorem profile_sq (n : ℕ) {v : Fin (n+2) → ℝ} (ht : 2 ≤ t) (hv : colSq v = 1) :
    colSq (field n (G n t) v) ≤ 16 * P n t (v 0) := by
  rw [field_identity n hv]
  have hx := first_mem hv
  have hp := (P_mem n ht hx).1
  have hq := g_sq n ht hx
  rcases n with _|_|n
  · rw [G,div_pow,div_mul_eq_mul_div]
    have hh := (h_zero ht hx).1
    have hh' := (by norm_num : (0:ℝ) < 1/2).trans_le hh
    rw [div_le_iff₀ (by positivity)]
    exact hq.trans (by nlinarith only
      [mul_le_mul_of_nonneg_left (show 1 ≤ 16*h 0 t (v 0)^2 by nlinarith) hp.le])
  · have hr : ridge t (v 0) = h 1 t (v 0) + 1 := by rw [ridge,h];ring
    have hh := h_one ht hx
    have he : G 1 t (v 0) = g 1 t (v 0) * (2*ridge t (v 0)/h 1 t (v 0)) := by
      have hd := width_pos ht hx
      have hi := zero_lt_one.trans_le (ridge_ge ht hx)
      have hj := zero_lt_one.trans_le hh
      have ht' : 0 < t := by linarith
      rw [G,g,g]; field_simp
    have hk : (2*ridge t (v 0)/h 1 t (v 0))^2 ≤ 16 := by
      have hj := zero_lt_one.trans_le hh
      rw [div_pow,div_le_iff₀ (by positivity),hr]
      nlinarith
    rw [he,mul_pow,mul_comm (_^2),mul_assoc]
    exact mul_le_mul hk hq (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sq_le hx))) (by norm_num)
  · rw [G];linarith

end CLRT.ExactFavor
