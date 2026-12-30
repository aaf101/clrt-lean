module

public import CLRT.AngularKernelLaw
public import CLRT.NuisanceSequence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace CLRT.Scale

variable {k : ℕ}

private def clip : ℝ → Angle := projIcc 0 1 zero_le_one

private theorem clip_cont : Continuous clip := continuous_projIcc

private theorem clip_law (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt) :
    (Nuisance.angularLaw i μ hA).map clip = angularLaw i hA μ := by
  apply Subtype.ext
  change ((Nuisance.angularLaw i μ hA).map clip : Measure Angle) = (angularLaw i hA μ : Measure Angle)
  rw [ProbabilityMeasure.toMeasure_map, Nuisance.angularLaw, angularLaw]
  simp only [ProbabilityMeasure.coe_mk, Measure.map_finset_sum clip_cont.measurable.aemeasurable,
    Measure.map_smul _ clip_cont.measurable.aemeasurable, Measure.map_dirac]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : Nuisance.angle x = angle x := by rw [Nuisance.angle, angle, div_pow]
  rw [he, clip, projIcc_of_mem _ (Ioc_subset_Icc_self (angle_mem x))]
  rfl

private theorem support_angular (i : Fin k) {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}
    {hA : ∀ n, 0 < A n} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun n => Nuisance.angularLaw i (μ n) (hA n)) atTop (𝓝 ν)) :
    ∀ᵐ v ∂(ν : Measure ℝ), v ∈ Icc (0:ℝ) 1 := by
  have hm (n : ℕ) : (Nuisance.angularLaw i (μ n) (hA n) : Measure ℝ) (Icc (0:ℝ) 1)ᶜ = 0 := by
    simp only [Nuisance.angularLaw, ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have he : Nuisance.angle x = angle x := by rw [Nuisance.angle, angle, div_pow]
    rw [he, indicator_of_notMem
      (notMem_compl_iff.mpr (Ioc_subset_Icc_self (angle_mem x))), mul_zero]
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isClosed_Icc (a := (0:ℝ)) (b := 1)).isOpen_compl
  simp only [hm, liminf_const, nonpos_iff_eq_zero] at hu
  exact ae_iff.mpr hu

private theorem real_angular (U C s : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    angular U (↑(s^2/2 : ℝ)) (↑(C*Real.sqrt (1-v)*s)) ↑(Real.sqrt v) =
      ↑(Real.exp U * angularIntegrand C s v) := by
  by_cases hz : v = 0
  · subst v
    simp only [sub_zero, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_zero, angular_zero,
      angularIntegrand, ite_true]
    push_cast
    ring
  have hz' : (Real.sqrt v : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne hv.1 (Ne.symm hz))).ne'
  rw [angular_nonzero _ _ _ hz', angularIntegrand, ite_eq_right hz,
    ← Complex.ofReal_pow, Real.sq_sqrt hv.1, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    show (s^2/2)*v = v*s^2/2 by ring,
    show C*Real.sqrt (1-v)*s*Real.sqrt v = C*Real.sqrt (v*(1-v))*s by
      rw [Real.sqrt_mul hv.1]; ring]
  push_cast
  rfl

/-- Real form of the complex limit in `eq:angulartransform`. The weight outside
the integral is positive for τ > 0. The equality includes the endpoint v = 0. -/
theorem angularKernel_real {τ : ℝ} (hτ : 0 < τ) (C s : ℝ) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) :
    angularKernel (1/τ) ↑(τ*C^2) ↑(τ*s^2) ↑(τ*C*s) v =
      ↑(2*τ * Real.exp (-(s^2+C^2)/2) * (Real.exp (C^2*v/2) * angularIntegrand C s v)) := by
  have he : -(τ*s^2+τ*C^2*Real.sqrt (1-v)^2)*(1/τ)/2 =
      -(s^2+C^2)/2 + C^2*v/2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hv.2)]
    field_simp
    ring
  have h₁ : τ*s^2*(1/τ)/2 = s^2/2 := by field_simp
  have h₂ : τ*C*s*Real.sqrt (1-v)*(1/τ) = C*Real.sqrt (1-v)*s := by field_simp
  rw [angularKernel, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  simp only [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div, he, h₁, h₂]
  rw [real_angular _ _ _ hv, Real.exp_add, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- The weighted identity in `eq:angulartransform` from smallness at w = τs²/A².
Here C = √(c*/τ), so that c* = τC². The resulting integral is the input expected
by `Nuisance.small_of_angular` and `Nuisance.prepare`. -/
theorem angular_identity (i : Fin k) {A : ℕ → ℝ} {τ C : ℝ} {c : ℕ → ℝ}
    {μ : ℕ → FinitePrior Alt} {ν : ProbabilityMeasure ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C) (hAp : ∀ n, 0 < A n) (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ n in atTop, Z τ (μ n) * Real.exp ((A n)^2 / (2*τ)) / (A n)^(k+4) ≤
      N i (A n) (μ n))
    (hν : Tendsto (fun n => Nuisance.angularLaw i (μ n) (hAp n)) atTop (𝓝 ν))
    (hc : Tendsto c atTop (𝓝 (τ*C^2))) (s : ℝ)
    (hz : Tendsto (fun n => Tavg i (A n) (μ n) (↑(τ*s^2)/(A n:ℂ)^2)
      (c n) (↑(Real.sqrt (τ*c n)*s)/(A n:ℂ))) atTop (𝓝 0)) :
    (∫ v, Real.exp (C^2*v/2) * angularIntegrand C s v ∂(ν : Measure ℝ)) = 0 := by
  have hν' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν clip_cont
  simp only [clip_law] at hν'
  have hg := ((hc.const_mul τ).sqrt.mul_const s).ofReal
  rw [show τ*(τ*C^2) = (τ*C)^2 by ring, Real.sqrt_sq (mul_nonneg hτ.le hC)] at hg
  have hl := angular_average i hτ hAp hA hN hν' hc.ofReal
    (tendsto_const_nhds (x := ((τ*s^2:ℝ):ℂ))) hg
  have he := tendsto_nhds_unique hl hz
  have hf : Continuous (fun v : Angle => angularKernel (1/τ)
      ↑(τ*C^2) ↑(τ*s^2) ↑(τ*C*s) v) :=
    (angular_continuous _ _ _ _).comp_continuous continuous_subtypeVal (fun v => v.property)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable clip_cont.measurable hf.stronglyMeasurable] at he
  have hq : (∫ v, ((2*τ * Real.exp (-(s^2+C^2)/2) *
      (Real.exp (C^2*v/2) * angularIntegrand C s v) : ℝ) : ℂ) ∂(ν : Measure ℝ)) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [support_angular i hν] with v hv
    rw [clip, projIcc_of_mem _ hv]
    exact (angularKernel_real hτ C s hv).symm
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero, integral_const_mul] at hq
  exact (mul_eq_zero.mp hq).resolve_left (by positivity)

end CLRT.Scale
