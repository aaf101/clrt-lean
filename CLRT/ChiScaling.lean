module

public import CLRT.Independence
import CLRT.Sphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT
open Conditional (gaussian)
variable {k : ℕ}

namespace ChiScaling

private def pdf (x : Fin k → ℝ) : ℝ :=
  ∏ j, gaussianPDFReal 0 1 (x j)

private theorem nonneg (x : Fin k → ℝ) : 0 ≤ pdf x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem rectangle (s : Fin k → Set ℝ) :
    (∫⁻ x in univ.pi s, ENNReal.ofReal (pdf x)) =
      ∏ j, gaussianReal 0 1 (s j) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  have hi : Integrable pdf (Measure.pi fun j => (volume : Measure ℝ).restrict (s j)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ nonneg)]
  unfold pdf
  rw [integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [gaussianReal_apply _ one_ne_zero,
      ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).restrict
        (ae_of_all _ (gaussianPDFReal_nonneg _ _))]
    rfl
  exact fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)


private theorem gaussian_density (f : (Fin k → ℝ) → ℝ) :
    (∫ y, f y ∂gaussian 0) = ∫ y, pdf y * f y := by
  have h : gaussian (0 : Fin k → ℝ) = volume.withDensity (fun y => ENNReal.ofReal (pdf y)) := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    exact rectangle s
  have hm : Measurable (fun y : Fin k → ℝ => ENNReal.ofReal (pdf y)) := by
    unfold pdf
    have h' := measurable_gaussianPDFReal 0 1
    fun_prop
  rw [h, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (nonneg _), smul_eq_mul]

private theorem pdf_scale (a : ℝ) (x : Fin k → ℝ) :
    pdf (a • x) = pdf x * Real.exp ((1-a^2) * colSq x / 2) := by
  unfold pdf colSq
  rw [Finset.mul_sum, Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

private theorem scaled (f : (Fin k → ℝ) → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ y, f y ∂gaussian 0) =
      ∫ x, (a^k * Real.exp ((1-a^2) * colSq x / 2)) * f (a • x) ∂gaussian 0 := by
  rw [gaussian_density, gaussian_density]
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun x => pdf x * f x) a (hR := ha.le)
  rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at h
  calc
    _ = a^k * ∫ x, pdf (a • x) * f (a • x) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k ha.ne'), one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [pdf_scale]
      ring

end ChiScaling

/-- `sec:calproof`. Scaling the Gaussian column by a positive factor a
multiplies its squared length by a² and contributes the Jacobian a^k.
This also covers the degenerate law in dimension zero. -/
theorem chi_scale (k : ℕ) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ y, f y ∂chiSqLaw k) =
      ∫ x, (a^k * Real.exp ((1-a^2)*x/2)) * f (a^2*x) ∂chiSqLaw k := by
  have hc : Measurable (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have ht : Measurable (fun x : ℝ => (a^k * Real.exp ((1-a^2)*x/2)) * f (a^2*x)) := by
    fun_prop
  unfold chiSqLaw
  rw [integral_map hc.aemeasurable hm.aestronglyMeasurable,
    integral_map hc.aemeasurable ht.aestronglyMeasurable]
  simpa only [colSq_smul] using ChiScaling.scaled (k := k) (fun y => f (colSq y)) ha

end CLRT
