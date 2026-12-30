module

public import CLRT.FavorFieldDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

theorem residual_le_width (ht : 2 ≤ t) (x : ℝ) : 1-x^2 ≤ width t x :=
  le_add_of_nonneg_right (scale_mem ht).1.le

theorem P_mem (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    P n t x ∈ Ioc (0:ℝ) 2 := by
  have hd := width_pos ht hx
  have he := width_ge t hx
  have hh := ridge_ge ht hx
  have hp := zero_lt_one.trans_le hh
  obtain ⟨hs,hs'⟩ := scale_mem ht
  constructor
  · rcases n with _|_|n <;> simp only [P] <;> positivity
  rcases n with _|_|n
  · have he' : scale t ≤ √(width t x) := le_sqrt_of_sq_le (by nlinarith)
    have h : scale t * (scale t/(width t x*√(width t x))) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
      exact mul_le_mul he he' hs.le hd.le
    rw [P,mul_add,mul_one]
    linarith
  · have h₁ : scale t * (1/(width t x * ridge t x ^ 2)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_one]
      exact he.trans (le_mul_of_one_le_right hd.le (by nlinarith))
    have h₂ : scale t * (scale t/(width t x^2 * ridge t x)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,← sq]
      exact (pow_le_pow_left₀ hs.le he 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) hh)
    rw [P,mul_add]
    linarith
  · rw [P,div_le_iff₀ hd]
    linarith

theorem g_sq (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    g n t x ^ 2 * (1-x^2) ≤ P n t x := by
  have hd := width_pos ht hx
  have hh := zero_lt_one.trans_le (ridge_ge ht hx)
  have ht' : 0 < t := by linarith
  have hs := (scale_mem ht).1
  have h : x^2*(1-x^2) ≤ width t x :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (sq_le hx)) (sq_le hx)).trans
      (residual_le_width ht x)
  rcases n with _|_|n
  · have hl : scale t ≤ P 0 t x := by
      rw [P]
      exact le_mul_of_one_le_right hs.le (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ hl
    rw [g,div_pow,mul_pow,sq_sqrt hd.le,scale]
    field_simp
    exact h
  · have hl : scale t * (1/(width t x*ridge t x^2)) ≤ P 1 t x := by
      rw [P]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hs.le
    refine le_trans ?_ hl
    rw [g,scale]
    field_simp
    exact h
  · rw [g,P,scale]
    field_simp
    exact h

private theorem lower_zero (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t^2 * P 0 t x - 3 ≤ t * negDiv 0 (g 0 t) x := by
  have ht' : 0 < t := by linarith
  have hd := width_pos ht hx
  have he := width_ge t hx
  have hs := residual_le_width ht x
  have hsn := sub_nonneg.mpr (sq_le hx)
  have h₁ : 1-x^2 ≤ √(width t x) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have h₂ : (1-x^2)/√(width t x) ≤ 1 := (div_le_one (by positivity)).mpr h₁
  have h₃ : (1-x^2)*scale t/(width t x*√(width t x)) ≤ 1 := by
    rw [div_le_one (by positivity),mul_comm]
    exact mul_le_mul he h₁ hsn hd.le
  have he' : t^2 * P 0 t x = 1+scale t/(width t x*√(width t x)) := by
    rw [P,← mul_assoc,scale]
    field_simp
  rw [he',negDiv_zero ht hx]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

private theorem lower_one (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t^2 * P 1 t x - 5 ≤ t * negDiv 1 (g 1 t) x := by
  have ht' : 0 < t := by linarith
  have hd := width_pos ht hx
  have he := width_ge t hx
  have hs := residual_le_width ht x
  have hsn := sub_nonneg.mpr (sq_le hx)
  have hδ := (scale_mem ht).1
  have hh := ridge_ge ht hx
  have hp := zero_lt_one.trans_le hh
  have h₁ : (1-x^2)/(width t x*ridge t x) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hs.trans (le_mul_of_one_le_right hd.le hh))
  have h₂ : (1-x^2)^2/(width t x^2*ridge t x^2) ≤ 1 := by
    rw [← mul_pow,← div_pow]
    exact pow_le_one₀ (by positivity) h₁
  have h₃ : (1-x^2)*scale t/(width t x^2*ridge t x) ≤ 1 := by
    rw [div_le_one (by positivity),sq (width t x)]
    exact (mul_le_mul hs he hδ.le hd.le).trans (le_mul_of_one_le_right (by positivity) hh)
  have h₄ : 1/(width t x*ridge t x^2) ≤ scale t/(width t x^2*ridge t x)
      + 2*(1-x^2)/(width t x^2*ridge t x^2) := by
    field_simp
    linarith only [hsn,mul_le_mul_of_nonneg_left hh hδ.le,
      show width t x = 1-x^2+scale t from rfl]
  have he' : t^2 * P 1 t x =
      1/(width t x*ridge t x^2)+scale t/(width t x^2*ridge t x) := by
    rw [P,← mul_assoc,scale]
    field_simp
  rw [he',negDiv_one ht hx]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

private theorem lower_high (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t^2 * P (n+2) t x - 2 ≤ t * negDiv (n+2) (g (n+2) t) x := by
  have ht' : 0 < t := by linarith
  have hd := width_pos ht hx
  have hδ := (scale_mem ht).1
  have he : t^2*P (n+2) t x = 1/width t x := by rw [P,scale];field_simp
  have hs := residual_le_width ht x
  rw [negDiv_high n ht hx,he]
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (mul_nonneg (sq_nonneg x) hd.le),mul_nonneg (sq_nonneg x) hδ.le,
      mul_le_mul_of_nonneg_right hs hd.le]

theorem negDiv_lower (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    t*P n t x - ((n:ℝ)+5)/t ≤ negDiv n (g n t) x := by
  have ht' : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ ht'
  rw [mul_sub,mul_div_cancel₀ _ ht'.ne',← mul_assoc,← sq]
  rcases n with _|_|n
  · exact le_trans (by norm_num;linarith) (lower_zero ht hx)
  · exact le_trans (by norm_num;linarith) (lower_one ht hx)
  · exact le_trans (by gcongr;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])
      (lower_high n ht hx)

end CLRT.Favor
