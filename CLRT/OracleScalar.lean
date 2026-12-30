module

public import CLRT.FirstOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CLRT.Oracle

/-- Reflection symmetry of the normal acceptance probability in `sec:dirproof`. -/
theorem miss_abs (z a : ℝ) (hz : 0 ≤ z) :
    FirstOrder.miss z |a| = FirstOrder.miss z a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · simpa only [abs_of_nonpos ha, abs_of_nonneg hz] using FirstOrder.miss_even |z| a

private def primitive (x : ℝ) := ∫ y in (0:ℝ)..x, gaussianPDFReal 0 1 y

private theorem primitive_sub (x y : ℝ) :
    primitive x - primitive y = ∫ t in y..x, gaussianPDFReal 0 1 t :=
  intervalIntegral.integral_interval_sub_left
    (integrable_gaussianPDFReal _ _).intervalIntegrable
    (integrable_gaussianPDFReal _ _).intervalIntegrable

private theorem miss_primitive {z : ℝ} (hz : 0 ≤ z) (v : ℝ) :
    FirstOrder.miss z v = primitive (z-v) - primitive (-z-v) := by
  rw [primitive_sub, ← intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (neg_le_self hz), FirstOrder.miss, integral_Icc_eq_integral_Ioc]
  simp only [gaussianPDFReal_sub,zero_add]

private def envelope (Z : ℝ) :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (Z^2 / 2)

private theorem envelope_pos (Z : ℝ) : 0 < envelope Z := by
  unfold envelope
  positivity

private theorem pdf_bound {Z x A : ℝ} (ha : 0 ≤ A) (hx : x ≤ Z - A/2) :
    ‖gaussianPDFReal 0 1 x‖ ≤ envelope Z * Real.exp (-(A^2)/16) := by
  have ht : A^2 ≤ (2 * (Z-x))^2 := pow_le_pow_left₀ ha (by linarith) _
  have he : -(x^2)/2 ≤ Z^2/2 + -(A^2)/16 := by nlinarith [sq_nonneg (Z+x)]
  rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,envelope,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem primitive_bound {Z A x y : ℝ} (ha : 0 ≤ A)
    (hx : x ≤ Z - A/2) (hy : y ≤ Z - A/2) :
    |primitive x - primitive y| ≤ envelope Z * Real.exp (-(A^2)/16) * |x-y| := by
  rw [primitive_sub,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun _ ht => pdf_bound ha (le_trans ht.2 (max_le hy hx))

/-- `sec:dirproof`. Changing the threshold and projected mean perturbs
the acceptance probability by a Lipschitz bound with a Gaussian envelope.
Both endpoints remain below `Z - A/2`. -/
theorem scalar_rate (Z : ℝ) (hZ : 0 < Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w v A : ℝ, z ∈ Icc 0 Z → w ∈ Icc 0 Z →
      0 ≤ A → A/2 ≤ v → v ≤ A →
      |FirstOrder.miss z v - FirstOrder.miss w A| ≤
        C * Real.exp (-(A^2)/16) * (|z-w| + |v-A|) := by
  refine ⟨2 * envelope Z, mul_pos (by norm_num) (envelope_pos Z), ?_⟩
  rintro z w v A ⟨hz,hu⟩ ⟨hw,ht⟩ ha hv _
  have hi := primitive_bound (Z := Z) (x := z-v) (y := w-A) ha (by linarith) (by linarith)
  have hl := primitive_bound (Z := Z) (x := -z-v) (y := -w-A) ha (by linarith) (by linarith)
  have he : 0 ≤ envelope Z * Real.exp (-(A^2)/16) :=
    mul_nonneg (envelope_pos Z).le (Real.exp_pos _).le
  have h₁ : |z-v-(w-A)| ≤ |z-w| + |v-A| := by
    rw [show z-v-(w-A) = (z-w)-(v-A) by ring]
    exact abs_sub _ _
  have h₂ : |-z-v-(-w-A)| ≤ |z-w| + |v-A| := by
    rw [show -z-v-(-w-A) = -((z-w)+(v-A)) by ring,abs_neg]
    exact abs_add_le _ _
  rw [miss_primitive hz,miss_primitive hw,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hi.trans (mul_le_mul_of_nonneg_left h₁ he))
    (hl.trans (mul_le_mul_of_nonneg_left h₂ he))).trans_eq (by ring))

end CLRT.Oracle
