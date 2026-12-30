module

public import CLRT.FavorOuterIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bounds in the chosen direction for the directional test in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor.Outer
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open Conditional Reserve.Shell

variable {c C z L D : ℝ} {u : Fin (n+2) → ℝ}

theorem axis_unit (n : ℕ) : colSq (axis n) = 1 := by
  simp [colSq,axis,Pi.single_apply]

private theorem rate_mem (n : ℕ) (hb : 2 ≤ b) (hl : 1 ≤ log b) :
    axisRate n b ∈ Icc (1/b) 1 := by
  have hp : 0 < b := by linarith
  have h : 1/b ≤ 1 := (div_le_one hp).mpr (by linarith)
  rcases n with _|_|n
  · simpa [axisRate] using h
  · change 1/log b ∈ Icc (1/b) 1
    exact ⟨one_div_le_one_div_of_le (zero_lt_one.trans_le hl)
      (by linarith [log_le_sub_one_of_pos hp]),(div_le_one (zero_lt_one.trans_le hl)).mpr hl⟩
  · simpa [axisRate] using h

private theorem rate_compare (n : ℕ) (hb : 2 ≤ b) (hl : 1 ≤ log b)
    (ht : 2 ≤ t) (hlt : 1 ≤ log t) (hbt : t ≤ 2*b) :
    axisRate n b/2 ≤ axisRate n t := by
  have hp : 0 < t := by linarith
  have h₁ : 0 < b := by linarith
  have h : log t ≤ 2*log b := by
    have he := Real.log_le_log hp (show t ≤ b^2 by nlinarith)
    rw [log_pow] at he;push_cast at he;exact he
  rcases n with _|_|n
  · change 1/b/2 ≤ 1/t
    field_simp
    linarith
  · change 1/log b/2 ≤ 1/log t
    have h₂ := zero_lt_one.trans_le hl
    have h₃ := zero_lt_one.trans_le hlt
    field_simp
    linarith
  · simp [axisRate]
    norm_num

theorem axis_target (n : ℕ) (hc : 0 < c) (hz : 0 < z) (ha : 0 < a) (L : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      Target a b c z L (axis n) (a*sinh (a*z)*c/40 * axisRate n b/b^2) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (2*L),
    eventually_ge_atTop A,eventually_ge_atTop (2*A)] with b hb hL h₁ h₂
  have hl : 1 ≤ log b := hA _ h₁
  have hmb := rate_mem n (by linarith : 2 ≤ b) hl
  have hp : 0 < b := by linarith
  have hs := sinh_pos_iff.mpr (show 0 < a*z by positivity)
  constructor
  · have hk : axisRate n b ≤ 40*b^2 := by nlinarith [hmb.2]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (amplitude_le ha hz) hc.le).trans_eq
      (show 2*z*a^2*cosh (a*z)*c = 2*c*z*a^2*cosh (a*z) by ring))
    rw [div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hk (show 0 ≤ a*sinh (a*z)*c/40 by positivity)
      using 1
    ring
  refine Or.inr ⟨hL,?_⟩
  intro t ht
  have ht' : 2 ≤ t := by linarith [ht.1]
  have hlt : 1 ≤ log t := hA _ (by linarith [ht.1])
  have hr := rate_compare n (by linarith) hl ht' hlt ht.2
  have hP := (P_axis n ht' hlt).1
  have hbt := pow_le_pow_left₀ (show 0 ≤ t by linarith) ht.2 2
  have hw : 0 ≤ axisRate n b := (by positivity : 0 ≤ 1/b).trans hmb.1
  have h : axisRate n b*t^2 ≤ 40*P n t 1*b^2 := by
    linarith only [mul_le_mul_of_nonneg_left hbt hw,
      mul_le_mul_of_nonneg_right hr (sq_nonneg b),mul_le_mul_of_nonneg_right hP (sq_nonneg b)]
  have h₀ : 0 < t := by linarith
  rw [show axis n 0 = 1 by simp [axis]]
  field_simp
  linarith only [h]

theorem axis_absorb (n : ℕ) (hD : 0 < D) (a z M : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      D/2*axisRate n b/b^2 ≤ D*axisRate n b/b^2-M*shape a b z := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (M*a^2*cosh (a*z)/(D/2))]
    with b hb hl he
  have hp : 0 < b := by linarith
  have h := (div_le_iff₀' (half_pos hD)).mp he
  have h₁ : M*shape a b z ≤ D/2*axisRate n b/b^2 := by
    unfold shape
    rw [← mul_div_assoc,← mul_assoc]
    calc
      _ ≤ (D/2*b)/b^4 := by
        exact div_le_div₀ (by positivity) h (by positivity) (by gcongr;linarith)
      _ = D/2*(1/b)/b^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rate_mem n hb hl).1 (half_pos hD).le) (sq_nonneg b)
  rw [le_sub_iff_add_le]
  exact (add_le_add le_rfl h₁).trans_eq (by ring)

end CLRT.Favor.Outer
