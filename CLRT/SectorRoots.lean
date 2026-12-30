module

public import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Complex
namespace CLRT.Sector

theorem sqrt_right {T : ℂ} (h : 0 < T.re) : 0 < (Complex.sqrt T).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_pos.mpr (half_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) h))

private theorem slope {z : ℂ} (h : 0 ≤ z.re) :
    |(Complex.sqrt z).im| ≤ (Complex.sqrt z).re := by
  have hr : 0 ≤ (Complex.sqrt z).re := by
    rw [Complex.sqrt,Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hu := congrArg Complex.re (sqrt_sq z)
  rw [sq,Complex.mul_re] at hu
  apply le_of_sq_le_sq _ hr
  rw [sq_abs]
  nlinarith

theorem low_sign {T : ℂ} (h : T.im ≤ 0) : 0 ≤ (low T).re ∧ (low T).im ≤ 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (slope (z := I*T) (by simpa using h))
  rw [low,sqrt_neg_I,mul_assoc]
  simp [mul_re,mul_im]
  constructor
  · linarith
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem high_sign {T : ℂ} (h : 0 ≤ T.im) : 0 ≤ (high T).re ∧ 0 ≤ (high T).im := by
  obtain ⟨hl,hu⟩ := abs_le.mp (slope (z := -I*T) (by simpa using h))
  rw [high,sqrt_I,mul_assoc]
  simp [mul_re,mul_im]
  rw [neg_mul] at hl hu
  constructor <;> linarith

end CLRT.Sector
