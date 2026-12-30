module

public import CLRT.AngularTransport
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Bounds for the triangular change of scale in `lem:flat`

The loss from moving off the positive axis depends quadratically
on the imaginary part of the scale.
-/

@[expose] public section
noncomputable section
open Finset
namespace CLRT.Kummer

private theorem ratio_gap {l : ℂ} {a : ℝ} (hl : a ≤ l.re) :
    (‖l‖ - l.re) * a ≤ l.im^2/2 := by
  have he := Complex.sq_norm_sub_sq_re l
  have he' := mul_le_mul_of_nonneg_left
    (show 2*a ≤ ‖l‖ + l.re by linarith [Complex.re_le_norm l])
    (sub_nonneg.mpr (Complex.re_le_norm l))
  nlinarith

private theorem radius_gap {l : ℂ} {a r : ℝ} (ha : 0 < a)
    (hl : a ≤ l.re) (hr : 0 ≤ r) :
    (‖l‖ + r) / ‖l+r‖ ≤ 1 + l.im^2 * r / (2*a^3) := by
  have hn : a ≤ ‖l‖ := hl.trans (Complex.re_le_norm _)
  have hp : a ≤ ‖l+r‖ :=
    le_trans (by simp; linarith : a ≤ (l+(r:ℂ)).re) (Complex.re_le_norm _)
  have hx : (‖l‖ + r)^2 - ‖l+r‖^2 = 2 * (‖l‖ - l.re) * r := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [Complex.sq_norm_sub_sq_re l]
  have hu : (‖l‖ + r - ‖l+r‖) * (2*a) ≤ 2 * (‖l‖ - l.re) * r := by
    rcases le_total (‖l‖+r) ‖l+r‖ with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))
        (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Complex.re_le_norm l))) hr)
    · rw [← hx, sq_sub_sq]
      rw [mul_comm (‖l‖ + r - ‖l+r‖)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)
  have hv : (‖l‖ + r - ‖l+r‖) * (2*a)*a ≤ l.im^2*r := by
    exact (mul_le_mul_of_nonneg_right hu ha.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right (ratio_gap hl) hr])
  have hw := mul_le_mul_of_nonneg_right hp (show 0 ≤ l.im^2*r by positivity)
  rw [div_le_iff₀ (ha.trans_le hp)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv ha.le]

private theorem transport_majorant {l s : ℂ} {r : ℝ} (hs : ‖s+1/2‖ ≤ 1)
    (hl : l ≠ 0) (hL : l+r ≠ 0) (hr : 0 ≤ r) (n m : ℕ) (hm : m ≤ n) :
    ‖transport s l r m (n-m)‖ ≤ ‖(l/(l+r))^s‖ *
      ((‖l‖ / ‖l+r‖)^m * (r / ‖l+r‖)^(n-m) * (n.choose m : ℝ)) := by
  have he := binom_unit hs m (n-m)
  rw [Nat.add_sub_of_le hm,Nat.choose_symm hm] at he
  rw [transport,Complex.cpow_add _ _ (div_ne_zero hl hL),Complex.cpow_natCast]
  simp only [norm_mul,norm_pow,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr]
  calc
    _ ≤ ‖(l/(l+r))^s‖ * (‖l‖ / ‖l+r‖)^m * (n.choose m : ℝ) *
        (r / ‖l+r‖)^(n-m) := by gcongr
    _ = _ := by ring

/-- Row sum in the proof of `lem:flat`. The prefactor stays
bounded on compact sets in the right half-plane. For real positive
scales there is no exponential loss. -/
theorem transport_bound {l s : ℂ} {a δ r : ℝ} (hs : ‖s+1/2‖ ≤ 1)
    (ha : 0 < a) (hl : a ≤ l.re) (hi : |l.im| ≤ δ) (hr : 0 ≤ r) (n : ℕ) :
    ∑ m ∈ range (n+1), ‖transport s l r m (n-m)‖ ≤
      ‖(l/(l+r))^s‖ * Real.exp (δ^2 * n * r / (2*a^3)) := by
  have hl' : l ≠ 0 := fun h => by simp [h] at hl; linarith
  have hL : l+r ≠ 0 := by
    have he : 0 < (l+(r:ℂ)).re := by simp; linarith
    intro h
    simp [h] at he
  refine (sum_le_sum (fun m hm => transport_majorant hs hl' hL hr n m
    (Nat.lt_succ_iff.mp (mem_range.mp hm)))).trans ?_
  rw [← mul_sum,← add_pow,← add_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ := radius_gap ha hl hr
  have h₂ : (‖l‖ + r) / ‖l+r‖ ≤ 1 + δ^2 * r / (2*a^3) := by
    refine h₁.trans ?_
    have he := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at he
    gcongr
  rw [show δ^2 * n * r / (2*a^3) = ↑n * (δ^2*r/(2*a^3)) by ring,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity)
    (h₂.trans (by rw [add_comm]; apply Real.add_one_le_exp)) n

end CLRT.Kummer
