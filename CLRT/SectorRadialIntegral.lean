module

public import CLRT.SectorRadialMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology Metric
namespace CLRT.Sector

private theorem triangle_fubini (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (w : ℂ) :
    (∫ p in triangle, f p.1 * Complex.exp ((1-w^2)*((p.2:ℂ)/2))
      ∂(chiSqLaw 1).prod (chiSqLaw (n+1))) =
    ∫ y in Icc (0:ℝ) 1, f y * ((Real.sqrt (1-y):ℂ)^(n+1) *
      g n (w^2*(1-(y:ℂ)))) ∂chiSqLaw 1 := by
  let H (p : ℝ × ℝ) := f p.1 * Complex.exp ((1-w^2)*((p.2:ℂ)/2))
  have hi : Integrable (triangle.indicator H) ((chiSqLaw 1).prod (chiSqLaw (n+1))) :=
    (integrable_indicator_iff triangle_compact.measurableSet).mpr
      ((show Continuous H by unfold H; fun_prop).continuousOn.integrableOn_compact triangle_compact)
  rw [← integral_indicator triangle_compact.measurableSet, integral_prod _ hi,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [chiSqLaw_nonneg 1] with y hy
  have he : (fun d => triangle.indicator H (y,d)) =
      (Icc (0:ℝ) (1-y)).indicator (fun d => H (y,d)) := by
    funext d
    simp only [indicator,triangle,mem_ofPred_eq,hy,true_and,mem_Icc,
      le_sub_iff_add_le']
  rw [he, integral_indicator measurableSet_Icc]
  by_cases h : y ≤ 1
  · rw [indicator_of_mem (show y ∈ Icc 0 1 from ⟨hy,h⟩)]
    simp only [H, integral_const_mul, residual_scale n (sub_nonneg.mpr h),Complex.ofReal_sub,
      Complex.ofReal_one]
  · rw [indicator_of_notMem (show y ∉ Icc 0 1 from fun hh => h hh.2),
      Icc_eq_empty (by linarith : ¬ (0:ℝ) ≤ 1-y), setIntegral_empty]


private theorem even_setIntegral (f : ℝ → ℂ) (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) : (∫ x in Icc (-1:ℝ) 1, f x) = 2 * ∫ x in (0:ℝ)..1, f x := by
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  simp only [he, neg_zero] at hn
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
      (hf.intervalIntegrable 0 _), ← hn,two_mul]

private theorem first_column (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ y in Icc (0:ℝ) 1, f y ∂chiSqLaw 1) =
      2 * ∫ x in (0:ℝ)..1, (gaussianPDFReal 0 1 x : ℂ) * f (x^2) := by
  have h : (fun x : ℝ => x^2) ⁻¹' Icc 0 1 = Icc (-1) 1 := by
    ext x
    simp only [mem_preimage,mem_Icc,sq_nonneg,true_and,sq_le_one_iff_abs_le_one,abs_le]
  rw [chiSqLaw_one, setIntegral_map measurableSet_Icc hf.aestronglyMeasurable
      (show Measurable (fun x : ℝ => x^2) by fun_prop).aemeasurable, h,
    ← integral_indicator measurableSet_Icc, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← even_setIntegral (fun x => (gaussianPDFReal 0 1 x : ℂ) * f (x^2)) (by
      unfold gaussianPDFReal; fun_prop) (by simp [gaussianPDFReal]),
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [indicator,Complex.real_smul]
  split <;> simp


private theorem density_factor (z : ℂ) (x : ℝ) :
    2 * (gaussianPDFReal 0 1 x : ℂ) *
      Complex.exp ((1-z^2)*((x:ℂ)^2/2)) =
    (Real.sqrt (2/Real.pi) : ℂ) * Complex.exp (-(z^2)*(x:ℂ)^2/2) := by
  have he : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2/Real.pi) := by
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_div (by norm_num)]
    have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Complex.ofReal_mul,
    Complex.ofReal_exp]
  rw [← mul_assoc, mul_assoc _ (Complex.exp _) _, ← Complex.exp_add]
  push_cast
  rw [show 2 * ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ = ↑(Real.sqrt (2/Real.pi)) by
    exact_mod_cast he]
  congr 2
  ring


/-- Appendix B.1, `lem:exact`. Integration over the first standardized
column gives the sector integral for all complex semiaxes. -/
theorem ellipsoid_integral (n : ℕ) (z w : ℂ) : ellipsoid n (z,w) =
    (↑(Real.sqrt (2/Real.pi)) : ℂ) * z * w^(n+1) * ∫ x in (0:ℝ)..1,
      Complex.exp (-(z^2)*(x:ℂ)^2/2) * (↑(Real.sqrt (1-x^2)) : ℂ)^(n+1) *
        g n (w^2*(1-(x:ℂ)^2)) := by
  have hg : Continuous (g n) := continuous_iff_continuousAt.mpr fun x =>
    (g_analytic n x).continuousAt
  simp only [ellipsoid,Complex.exp_add]
  rw [triangle_fubini n (fun x => Complex.exp ((1-z^2)*((x:ℂ)/2))) (by fun_prop),
    first_column _ (by fun_prop),
    show (↑(Real.sqrt (2/Real.pi)) : ℂ) * z * w^(n+1) =
      z * w^(n+1) * (↑(Real.sqrt (2/Real.pi)) : ℂ) by ring, mul_assoc (z * w^(n+1))]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Complex.ofReal_pow,← mul_assoc,density_factor]

end CLRT.Sector
