module

public import CLRT.PoleCalibrationAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Scale

private theorem scale_error {x c c₁ A t B η : ℝ}
    (ht : η ≤ t) (hη : 0 < η) (hB : 0 < B) (hA : 0 < A)
    (hx : |x-c| ≤ B/(A^2*t))
    (he : |x-c-c₁/(A^2*t)| ≤ B/(A^2*t)^2) :
    ‖(x:ℂ)-c‖ ≤ (B/η)/A^2 ∧
      ‖(t:ℂ)*((x:ℂ)-c) - (c₁:ℂ)/(A:ℂ)^2‖ ≤ (B/η)/A^4 := by
  have ht' := hη.trans_le ht
  have hb := div_le_div_of_nonneg_left hB.le hη ht
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · apply hx.trans
    rw [show B/(A^2*t) = (B/t)/A^2 by field_simp]
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
  · rw [show t*(x-c) - c₁/A^2 = t * (x-c-c₁/(A^2*t)) by field_simp,
      abs_mul,abs_of_pos ht']
    apply (mul_le_mul_of_nonneg_left he ht'.le).trans
    rw [show t*(B/(A^2*t)^2) = (B/t)/A^4 by field_simp]
    exact div_le_div_of_nonneg_right hb (by positivity)


/-- Appendix E. Uniform calibration on the interpolation segment.
Multiplication by t removes the denominator in the first correction. -/
theorem pole_calibration (n : ℕ) {α c η : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ A : ℝ in atTop, ∀ t ∈ Icc η (2*η),
      let u := (axisCut n α (A^2*t) : ℂ)
      let c₁ := (((n+2:ℕ):ℝ) - 1)*c
      ‖u-c‖ ≤ K/A^2 ∧ ‖(t:ℂ)*(u-c) - (c₁:ℂ)/(A:ℂ)^2‖ ≤ K/A^4 := by
  obtain ⟨B,hB,h⟩ := pole_axis n hα hc he
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hη
  refine ⟨B/η,div_pos hB hη,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop M)] with A hA hM'
  intro t hu
  obtain ⟨hx,hl⟩ := hM (A^2*t) (hM'.trans (mul_le_mul_of_nonneg_left hu.1 (sq_nonneg _)))
  dsimp only
  rw [show ((n+2:ℕ):ℝ) - 1 = (n:ℝ)+1 by push_cast; ring]
  exact scale_error hu.1 hη hB hA hx hl

end CLRT.Scale

