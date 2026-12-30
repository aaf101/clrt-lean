module

public import CLRT.ChiScaling
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The chi-square law as a gamma density, used in Lemma `lem:cal`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace CLRT.Laplace

private theorem gamma_integral {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (f : ℝ → ℝ) :
    (∫ y, f y ∂gammaMeasure a x) = ∫ y, gammaPDFReal a x y * f y := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF a x) from (measurable_gammaPDFReal a x).ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hx _), smul_eq_mul]

private theorem gamma_mgf {a x t : ℝ} (ha : 0 < a) (hx : 0 < x) (ht : t < x) :
    mgf id (gammaMeasure a x) t = (x/(x-t))^a := by
  have hxt := sub_pos.mpr ht
  let := isProbabilityMeasure_gammaMeasure ha hxt
  rw [mgf, gamma_integral ha hx]
  calc
    _ = ∫ _ : ℝ, (x/(x-t))^a ∂gammaMeasure a (x-t) := by
      rw [gamma_integral ha hxt]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [gammaPDFReal, id, Real.div_rpow hx.le hxt.le]
      split_ifs
      · rw [mul_assoc _ (Real.exp _), ← Real.exp_add, show -(x*y)+t*y = -((x-t)*y) by ring]
        field_simp [(Real.rpow_pos_of_pos hxt a).ne']
      · simp
    _ = _ := by simp

private theorem chi_mgf (n : ℕ) {x t : ℝ} (hx : 0 < x) (ht : t < x) :
    mgf id ((chiSqLaw (n+1)).map (fun y => y/(2*x))) t = (x/(x-t))^(((n:ℝ)+1)/2) := by
  have hxt := sub_pos.mpr ht
  have hpos := div_pos hx hxt
  have hf : Measurable (fun y : ℝ => Real.exp (t * (y / (2*x)))) := by fun_prop
  rw [mgf, integral_map (by fun_prop) (by fun_prop)]
  change (∫ y, Real.exp (t * (y / (2*x))) ∂chiSqLaw (n+1)) = _
  rw [chi_scale (n+1) (Real.sqrt_pos.mpr hpos) hf]
  calc
    _ = ∫ _ : ℝ, (Real.sqrt (x/(x-t)))^(n+1) ∂chiSqLaw (n+1) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [Real.sq_sqrt hpos.le, mul_assoc, ← Real.exp_add]
      have h : (1 - x/(x-t))*y/2 + t*(x/(x-t)*y/(2*x)) = 0 := by
        field_simp
        ring
      rw [h, Real.exp_zero, mul_one]
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hpos.le]
      simp
      ring_nf

private theorem analytic_mgf {μ : Measure ℝ} {x : ℝ} (hm : ∀ t < x, 0 < mgf id μ t) :
    AnalyticOnNhd ℂ (complexMGF id μ) {z | z.re < x} := by
  have h : Iio x ⊆ integrableExpSet id μ := by
    intro t ht
    by_contra hn
    exact (hm t ht).ne' (integral_undef hn)
  exact analyticOnNhd_complexMGF.mono fun _ hz => interior_maximal h isOpen_Iio hz

private theorem ext_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x : ℝ} (hx : 0 < x) (hp : ∀ t < x, 0 < mgf id ν t)
    (he : ∀ t < x, mgf id μ t = mgf id ν t) : μ = ν := by
  have hμ := analytic_mgf (μ := μ) (x := x) fun t ht => (he t ht).symm ▸ hp t ht
  have hd : IsPreconnected {z : ℂ | z.re < x} :=
    (convex_halfSpace_lt Complex.reLm.isLinear x).isPreconnected
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    have hi : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousWithinAt (x := (0 : ℝ))).tendsto_nhdsWithin
        (show MapsTo Complex.ofReal ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℂ) by intro y; simp)
    refine hi.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, he t ht]
  have h := hμ.eqOn_of_preconnected_of_frequently_eq (analytic_mgf hp) hd hx hfr
  apply Measure.ext_of_charFun
  funext t
  have hc := h (show (t : ℂ) * Complex.I ∈ {z : ℂ | z.re < x} by simp [hx])
  simpa only [complexMGF_mul_I aemeasurable_id, Measure.map_id] using hc

/-- In Lemma `lem:cal`, dividing a chi-square variate by twice the rate
gives a gamma variate whose shape is half the degrees of freedom. -/
theorem chi_scaled_gamma (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (chiSqLaw (n+1)).map (fun y => y/(2*x)) = gammaMeasure (((n:ℝ)+1)/2) x := by
  have ha : 0 < ((n:ℝ)+1)/2 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha hx
  apply ext_mgf hx
  · intro t ht
    rw [gamma_mgf ha hx ht]
    exact Real.rpow_pos_of_pos (div_pos hx (sub_pos.mpr ht)) _
  · intro t ht
    rw [gamma_mgf ha hx ht, chi_mgf n hx ht]

/-- Chi-square law in gamma notation, as used in Lemma `lem:cal`. -/
theorem chi_gamma (n : ℕ) :
    chiSqLaw (n+1) = gammaMeasure (((n:ℝ)+1)/2) (1/2) := by
  simpa [show 2*(1/2:ℝ) = 1 by norm_num] using chi_scaled_gamma n (x := 1/2) (by norm_num)

/-- The real integral change of variables for Lemma `lem:cal`.
The identity holds for any measurable integrand and in particular for
the bounded functions used in calibration. -/
theorem chi_scaled_integral (n : ℕ) {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f (y/(2*x)) ∂chiSqLaw (n+1)) =
      x^(((n:ℝ)+1)/2) / Real.Gamma (((n:ℝ)+1)/2) *
        ∫ y in Ioi (0:ℝ), y ^ (((n:ℝ)+1)/2-1) * Real.exp (-(x*y)) * f y := by
  have ha : 0 < ((n:ℝ)+1)/2 := by positivity
  rw [← integral_map (show Measurable (fun y : ℝ => y / (2*x)) by fun_prop).aemeasurable
    hf.aestronglyMeasurable, chi_scaled_gamma n hx, gamma_integral ha hx,
    ← integral_Ici_eq_integral_Ioi, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : 0 ≤ y
  · simp [hy, gammaPDFReal, mul_assoc]
  · simp [hy, gammaPDFReal]

end CLRT.Laplace
