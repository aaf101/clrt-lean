module

public import CLRT.ABCPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the sign of a test perturbation to a nonnegative integral in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

variable {q y u h l v : ℝ}

/-- Sign alignment converts an oriented integral into a positive
weight times an integral from the smaller to the larger endpoint. -/
theorem signed_gain (z : ℂ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hy : 0 ≤ y) (d : ℝ)
    (hv : v ∈ Icc (0:ℝ) 1) (hh : h*(y-u) ≤ 0) :
    (h:ℂ) * (J z q u d v - J z q y d v) =
      (↑|h|:ℂ) * ∫ t in min y u..max y u, slope z q t d v := by
  rcases lt_trichotomy y u with h₁|rfl|h₁
  · have h₂ : 0 ≤ h := le_of_not_gt fun ht =>
      hh.not_gt (mul_pos_of_neg_of_neg ht (sub_neg.mpr h₁))
    rw [min_eq_left h₁.le,max_eq_right h₁.le,abs_of_nonneg h₂,J_sub z hq hy hu d hv]
  · simp
  · have h₂ : h ≤ 0 := le_of_not_gt fun ht => hh.not_gt (mul_pos ht (sub_pos.mpr h₁))
    rw [min_eq_right h₁.le,max_eq_left h₁.le,abs_of_nonpos h₂,Complex.ofReal_neg,
      J_sub z hq hy hu d hv,intervalIntegral.integral_symm]
    ring

/-- On the positive real axis the kernel derivative is nonnegative. -/
theorem slope_nonneg (hl : 0 ≤ l) (hq : 0 ≤ q) (y d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ (slope l q y d v).re := by
  let f (x : ℝ) := (Real.exp (l*phase q y d v x) + Real.exp (l*phase q y d v (-x)))/2
  have he (x : ℝ) : symmPhase l q y d v x = ↑(f x) := by
    unfold symmPhase f
    push_cast
    rfl
  have hf (x : ℝ) : 0 ≤ f x := by unfold f; positivity
  have hi := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (f := f)
    fun x _ => hf x
  have hv' := sub_nonneg.mpr hv.2
  have h₀ := hv.1
  have hreal : slope l q y d v =
      Complex.ofReal (v/2 * (l*f 1 + (1-v)*q*l^2 * ∫ x in (0:ℝ)..1, f x)) := by
    rw [slope,J_eq]
    simp_rw [he,intervalIntegral.integral_ofReal]
    push_cast
    rfl
  rw [hreal,Complex.ofReal_re]
  have hp := hf 1
  positivity

theorem signed_gain_nonneg (hl : 0 ≤ l) (hq : 0 ≤ q) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (hh : h*(y-u) ≤ 0) :
    0 ≤ ((h:ℂ) * (J l q u d v - J l q y d v)).re := by
  rw [signed_gain l hq hu hy d hv hh,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_nonneg (abs_nonneg _)
  have hi := (slope_continuous l q d v).intervalIntegrable (μ := volume) (min y u) (max y u)
  have hle := (min_le_left y u).trans (le_max_left y u)
  rw [intervalIntegral.integral_of_le hle]
  refine le_trans ?_ (integral_re hi.1).le
  exact integral_nonneg fun t => slope_nonneg hl hq t d hv

end CLRT.ABC
