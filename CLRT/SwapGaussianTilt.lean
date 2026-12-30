module

public import CLRT.Sphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace CLRT.Swap
open Conditional (gaussian)
variable {k : ℕ}

private def density (m : Fin k → ℝ) (v : ℝ≥0) (x : Fin k → ℝ) :=
  ∏ i, gaussianPDFReal (m i) v (x i)

private theorem density_nonneg (m : Fin k → ℝ) (v : ℝ≥0) (x : Fin k → ℝ) :
    0 ≤ density m v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem product_density (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i => gaussianReal (m i) v) =
      volume.withDensity (fun t => ENNReal.ofReal (density m v t)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  have hi : Integrable (density m v) (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun i => gaussianPDFReal (m i) v)
      (fun i => (integrable_gaussianPDFReal (m i) v).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg m v))]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) v),
    ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral (m i) hv (s i)).symm
  · exact fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem density_integral (m : Fin k → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (f : (Fin k → ℝ) → ℝ) :
    (∫ t, f t ∂(Measure.pi fun i => gaussianReal (m i) v)) =
      ∫ t, density m v t * f t := by
  have hm : Measurable (fun t => ENNReal.ofReal (density m v t)) := by
    unfold density gaussianPDFReal
    fun_prop
  rw [product_density m hv,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (density_nonneg m v _),smul_eq_mul]

/-- `sec:logproof`. Variance of each coordinate after weighting by exp(-sq). -/
def tiltedVariance (s : ℝ) : ℝ≥0 := Real.toNNReal ((1+2*s)⁻¹)

private theorem variance_value {s : ℝ} (hs : 0 < s) :
    (tiltedVariance s : ℝ) = (1+2*s)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

private theorem scalar_tilt (m t : ℝ) {s : ℝ} (hs : 0 < s) :
    gaussianPDFReal m 1 t * Real.exp (-s*t^2) =
      (Real.sqrt (1+2*s))⁻¹ * Real.exp (-(s/(1+2*s))*m^2) *
        gaussianPDFReal (m/(1+2*s)) (tiltedVariance s) t := by
  have he : -(t-m)^2 / 2 + -s*t^2 =
      -(s/(1+2*s))*m^2 + -(t-m/(1+2*s))^2 / (2*(1+2*s)⁻¹) := by
    field_simp
    ring
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,variance_value hs]
  rw [mul_assoc,← Real.exp_add,he,Real.exp_add,
    Real.sqrt_mul (show 0 ≤ 2*Real.pi by positivity),Real.sqrt_inv]
  field_simp

private theorem tilted_density (m t : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    density m 1 t * Real.exp (-s*colSq t) =
      ((Real.sqrt (1+2*s))⁻¹ ^ k * Real.exp (-(s/(1+2*s))*colSq m)) *
        density (fun i => m i/(1+2*s)) (tiltedVariance s) t := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin k) _ => scalar_tilt (m i) (t i) hs)
  simpa only [density,colSq,Finset.mul_sum,Real.exp_sum,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

/-- `sec:logproof`. Completing squares gives the entire tilted law,
with mean m/(1+2s) and independent coordinates of variance (1+2s)⁻¹.
This unnormalized identity also applies to indicator functions. -/
theorem tilt_q (m : Fin k → ℝ) {s : ℝ} (hs : 0 < s) (f : (Fin k → ℝ) → ℝ) :
    (∫ T, Real.exp (-s * colSq T) * f T ∂gaussian m) =
      ((Real.sqrt (1+2*s))⁻¹ ^ k * Real.exp (-(s/(1+2*s))*colSq m)) *
        ∫ T, f T ∂(Measure.pi fun i => gaussianReal (m i/(1+2*s)) (tiltedVariance s)) := by
  have hv : tiltedVariance s ≠ 0 := by
    intro h
    have he := variance_value hs
    rw [h,NNReal.coe_zero] at he
    exact (show 0 < (1+2*s)⁻¹ by positivity).ne he
  rw [gaussian,density_integral m one_ne_zero,density_integral _ hv,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => by
    dsimp only
    rw [← mul_assoc,tilted_density m t hs,← mul_assoc])

/-- `sec:logproof`. The normalizing constant for the Gaussian tilt. -/
theorem exp_q (m : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ T, Real.exp (-s * colSq T) ∂gaussian m) =
      (Real.sqrt (1+2*s))⁻¹ ^ k * Real.exp (-(s/(1+2*s))*colSq m) := by
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    tilt_q m hs (fun _ => 1)

end CLRT.Swap
