module

public import CLRT.Ellipsoid
public import CLRT.ChiScaling
public import CLRT.ImplicitGraphCalib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT

private theorem first_scaled (n : ℕ) {z : ℝ} (hz : 0 < z) (d : ℝ) :
    (chiCalibration n).F (z^2 * (1 - d)) =
    ∫ x, z * Real.exp ((1-z^2)*x/2) * (Iic (1-d)).indicator (fun _ => (1:ℝ)) x
      ∂chiSqLaw 1 := by
  let s := Iic (z^2 * (1-d))
  change (chiSqLaw 1).real s = _
  rw [← integral_indicator_one (μ := chiSqLaw 1) (show MeasurableSet s from measurableSet_Iic),
    chi_scale 1 hz (f := s.indicator (1 : ℝ → ℝ)) (measurable_const.indicator measurableSet_Iic)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp [s, indicator, mem_Iic, mul_le_mul_iff_right₀ (sq_pos_of_pos hz)]


private def density (n : ℕ) (z w : ℝ) (x : ℝ × ℝ) : ℝ :=
  z * w^(n+1) * Real.exp ((1-z^2)*(x.1/2) + (1-w^2)*(x.2/2))

private theorem M_scaled (n : ℕ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    Calibration.M (chiCalibration n) (z^2) (w^2) =
      ∫ d in triangle, density n z w d ∂(chiSqLaw 1).prod (chiSqLaw (n+1)) := by
  have hi : Integrable (triangle.indicator (density n z w))
      ((chiSqLaw 1).prod (chiSqLaw (n+1))) :=
    (integrable_indicator_iff triangle_compact.measurableSet).mpr
      ((show Continuous (density n z w) by unfold density; fun_prop).continuousOn.integrableOn_compact
        triangle_compact)
  have hm : Measurable (fun d => (chiCalibration n).F (z^2 * (1-d/w^2))) :=
    (chiCalibration n).continuous.measurable.comp (by fun_prop)
  rw [Calibration.M, chi_scale (n+1) hw hm, ← integral_indicator triangle_compact.measurableSet,
    integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [chiSqLaw_nonneg (n+1)] with d hd
  rw [mul_div_cancel_left₀ d (sq_pos_of_pos hw).ne', first_scaled n hz, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [chiSqLaw_nonneg 1] with y hy
  simp only [indicator, triangle, mem_ofPred_eq, hy, hd, true_and, mem_Iic,
    le_sub_iff_add_le, density, Real.exp_add]
  simp only [← mul_div_assoc]
  split <;> ring

/-- Appendix B.1, `lem:exact`. The entire extension recovers the
actual CLRT acceptance probability for all positive axes. -/
theorem ellipsoid_real (n : ℕ) (z w : ℝ) (hz : 0 < z) (hw : 0 < w) :
    ellipsoid n (z,w) = ↑(Calibration.M (chiCalibration n) (z^2) (w^2)) := by
  rw [ellipsoid, M_scaled n hz hw, ← integral_const_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp [density, Complex.ofReal_exp]

/-- Regularity at every point of the real positive calibration branch. -/
theorem ellipsoid_regular (n : ℕ) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    deriv (fun s => ellipsoid n (z,s)) (w:ℂ) ≠ 0 :=
  deriv_calibration_ne_zero n (ellipsoid_real n) hz hw (ellipsoid_analytic n _)

end CLRT
