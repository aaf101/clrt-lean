module

public import CLRT.VolterraNormalized
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Returning to the original Volterra equation
-/

@[expose] public section
noncomputable section
open Set CLRT.Kummer
open Finset (range mem_range)
namespace CLRT.Volterra

/-- A row of `eq:volterra`, including the zeroth row. -/
def Equation (F : ℂ → ℂ) (s L c ω : ℂ) (w : ℕ → ℝ → ℂ) (n : ℕ) (x : ℝ) : Prop :=
  M (s+n) ((L-x)*c/2) * w n x =
    -(x:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) *
      ∑ m ∈ range (n+1), transport s (L-x) (↑((1-t)*x):ℂ) m (n-m) *
        kernel_M F s (L-↑(t*x)) c m ↑((1-t)*x) * w m (t*x)

/-- Recover weights from the normalized simultaneous solution. -/
def weights (F : ℂ → ℂ) (s L c ω : ℂ) (g : ℝ → ℂ) (n : ℕ) (x : ℝ) :=
  solve (movingRows F s L c) ω g n x / diag s (L-x) c n

variable {F : ℂ → ℂ} {s L c ω : ℂ} {g : ℝ → ℂ} {n : ℕ}
  {d x C δ a H : ℝ}

theorem weights_seed (h : Controlled (movingRows F s L c) ω g d C δ a H)
    (hx : x ∈ Icc 0 d) : weights F s L c ω g 0 x = g x := by
  rw [weights,h.zeroth hx]
  simp [diag]

theorem weights_initial (h : Controlled (movingRows F s L c) ω g d C δ a H)
    (hd : 0 ≤ d) (hn : 0 < n) : weights F s L c ω g n 0 = 0 := by
  rw [weights,h.at_origin hd hn,zero_div]

/-- `eq:volterra`. Every positive row of the unscaled system. -/
theorem weights_equation (h : Controlled (movingRows F s L c) ω g d C δ a H)
    (hn : 0 < n) (hx : x ∈ Icc 0 d) (he : M (s+n) ((L-x)*c/2) ≠ 0) :
    Equation F s L c ω (weights F s L c ω g) n x := by
  let b := solve (movingRows F s L c) ω g
  have hid : M (s+n) ((L-x)*c/2) * weights F s L c ω g n x = b n x := by
    rw [weights,diag,ite_eq_right hn.ne',mul_div_cancel₀ _ he]
  have hb : b n x = applyRows (movingRows F s L c) ω b n x := by
    simpa only [ite_eq_right hn.ne',add_zero] using h.equation n hx
  unfold Equation
  rw [hid,hb,applyRows,ite_eq_right hn.ne',neg_mul,← mul_neg,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold movingRows column weights b
  ring

/-- In the first row only the initial weight enters. -/
theorem zeroth_equation_iff (h : Controlled (movingRows F s L c) ω g d C δ a H)
    (hx : x ∈ Icc 0 d) :
    Equation F s L c ω (weights F s L c ω g) 0 x ↔
      M s ((L-x)*c/2) * g x =
        -(x:ℂ) * ∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) *
          (transport s (L-x) (↑((1-t)*x):ℂ) 0 0 *
            kernel_M F s (L-↑(t*x)) c 0 ↑((1-t)*x) * g (t*x)) := by
  simp only [Equation,Nat.cast_zero,add_zero,weights_seed h hx,zero_add,
    Finset.sum_range_one,Nat.sub_zero]
  apply iff_of_eq
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [weights_seed h (scaled_mem hx ht)]

private theorem linear_exp_bound {ε L : ℝ} (hδ : 0 ≤ δ)
    (hL : 0 ≤ L) (hx : x ∈ Icc 0 d) (he : 0 < ε)
    (hg : δ*d ≤ ε/2) (n : ℕ) :
    weight δ L n x ≤ Real.exp ((L*d)^2 / (2*ε)) * Real.exp (ε*n) := by
  have h₁ : δ * n * x ≤ ε/2*n := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx.2 hδ).trans hg) (Nat.cast_nonneg _)
  have h₂ : L * Real.sqrt n * x ≤ (L*d)^2/(2*ε) + ε/2*n := by
    refine (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ L * Real.sqrt n)).trans ?_
    have hs := sq_nonneg (L*d - ε * Real.sqrt n)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    field_simp
    linarith
  rw [weight,← Real.exp_add,Real.exp_le_exp]
  linarith

/-- `lem:flat`. The required weight estimate for every positive ε
after shrinking the width of the parameter neighborhood. -/
theorem weights_bound {ε J : ℝ}
    (h : Controlled (movingRows F s L c) ω g d C δ a H)
    (hJ : 1 ≤ J) (hx : x ∈ Icc 0 d)
    (hb : 0 < n → 1/J ≤ ‖M (s+n) ((L-x)*c/2)‖)
    (he : 0 < ε) (hg : δ*d ≤ ε/2) :
    ‖weights F s L c ω g n x‖ ≤
      J * H * 2 * Real.exp ((speed C a*d)^2/(2*ε)) * Real.exp (ε*n) := by
  have hJ' := zero_lt_one.trans_le hJ
  have hH := h.mnonneg
  have hl : 1/J ≤ ‖diag s (L-x) c n‖ := by
    rw [diag]
    split
    · rw [norm_one]
      exact one_div_le_one_div_of_le zero_lt_one hJ |>.trans_eq (one_div_one)
    · exact hb (Nat.pos_of_ne_zero ‹_›)
  have hw := linear_exp_bound h.dnonneg
    (speed_pos h.cpos h.apos).le hx he hg n
  rw [weights,norm_div]
  refine (div_le_div₀ (by positivity) ((h.solve_bound n hx).trans (mul_le_mul_of_nonneg_left hw
    (by positivity))) (by positivity) hl).trans_eq ?_
  rw [one_div,div_inv_eq_mul]
  ring

end CLRT.Volterra
