module

public import CLRT.Likelihood
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# First-order comparison at large signal lengths

This module treats the moving normal interval, the paired comparison,
and the integration argument of `prop:firstorder` and `sec:firstproof`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CLRT.FirstOrder

/-- The acceptance probability m(h) of the known-direction rule in
`prop:firstorder`, with z equal to the square root of the critical value. -/
def miss (z h : ℝ) : ℝ := ∫ s in Icc (-z) z, gaussianPDFReal h 1 s

private theorem miss_nonneg (z h : ℝ) : 0 ≤ miss z h :=
  integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

/-- The known-direction error in `prop:firstorder` is the probability
of the interval [-z,z] under the unit-variance normal with mean h. -/
theorem miss_eq_prob (z h : ℝ) :
    miss z h = (gaussianReal h 1).real (Icc (-z) z) := by
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  exact (ENNReal.toReal_ofReal (miss_nonneg z h)).symm

/-- Reflection symmetry in `sec:firstproof`. -/
theorem miss_even (z h : ℝ) : miss z (-h) = miss z h := by
  unfold miss
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_neg_eq_self ((Icc (-z) z).indicator (gaussianPDFReal (-h) 1))]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  have hm : -s ∈ Icc (-z) z ↔ s ∈ Icc (-z) z := by
    rw [Set.mem_Icc, Set.mem_Icc, neg_le_neg_iff, neg_le, and_comm]
  have he : gaussianPDFReal (-h) 1 (-s) = gaussianPDFReal h 1 s := by
    unfold gaussianPDFReal
    rw [show -s - -h = -(s - h) by ring, neg_sq]
  by_cases hs : s ∈ Icc (-z) z <;> simp [indicator, hm, he, hs]

private theorem pdf_translation (s h : ℝ) :
    gaussianPDFReal h 1 s = gaussianPDFReal 0 1 (s - h) := by
  rw [gaussianPDFReal_sub, zero_add]

private theorem integral_shift (s : ℝ) : (∫ h, gaussianPDFReal h 1 s) = 1 := by
  simp_rw [pdf_translation s]
  rw [integral_sub_left_eq_self, integral_gaussianPDFReal_eq_one _ one_ne_zero]

private theorem joint_integrable (z : ℝ) :
    Integrable (fun p : ℝ × ℝ => gaussianPDFReal p.1 1 p.2)
      (volume.prod (volume.restrict (Icc (-z) z))) := by
  have hm : Measurable (fun p : ℝ × ℝ => gaussianPDFReal p.1 1 p.2) := by
    rw [show (fun p : ℝ × ℝ => gaussianPDFReal p.1 1 p.2) =
      (fun p => gaussianPDFReal 0 1 (p.2 - p.1)) from funext (fun p => pdf_translation p.2 p.1)]
    exact (measurable_gaussianPDFReal _ _).comp (measurable_snd.sub measurable_fst)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · apply ae_of_all
    intro s
    simp only [pdf_translation s]
    exact (integrable_gaussianPDFReal _ _).comp_sub_left s
  · simp only [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      integral_shift]
    exact integrableOn_const

/-- Integrability of the normal error profile in `sec:firstproof`. -/
theorem miss_integrable (z : ℝ) : Integrable (miss z) volume :=
  (joint_integrable z).integral_prod_left

/-- Integrating the normal probability over shifts leaves twice the
threshold, the key constant of `prop:firstorder`. -/
theorem integral_miss {z : ℝ} (hz : 0 ≤ z) : (∫ h, miss z h) = 2 * z := by
  unfold miss
  rw [integral_integral_swap (f := fun h s => gaussianPDFReal h 1 s) (joint_integrable z)]
  simp only [integral_shift, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr (neg_le_self hz))]
  ring

private theorem integral_positive_half {z : ℝ} (hz : 0 ≤ z) :
    (∫ h in Ioi (0 : ℝ), miss z h) = z := by
  have he := integral_comp_neg_Ioi 0 (miss z)
  simp only [miss_even, neg_zero] at he
  have h := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (miss_integrable z)
  rw [compl_Ioi, ← he, integral_miss hz] at h
  linarith

private theorem cutoff_power (z h b : ℝ) :
    Scalar.power (Scalar.cutoff z) h b = 1 - miss z h := by
  have hr : Scalar.cutoff z =
      fun x : ℝ × ℝ => (Icc (-z) z)ᶜ.indicator (1 : ℝ → ℝ) x.1 * (1 : ℝ) := by
    funext x
    simp only [Scalar.cutoff, Set.indicator, Set.mem_compl_iff, Set.mem_Icc, ← abs_le,
      not_le, Pi.one_apply, mul_one]
  rw [Scalar.power, Scalar.law, hr, integral_prod_mul _ (fun _ : ℝ => (1 : ℝ)),
    integral_indicator_one measurableSet_Icc.compl, measureReal_compl measurableSet_Icc,
    miss_eq_prob]
  simp

/-- Pairing ±h at the same ancillary mean b in `prop:firstorder`.
No condition on power away from these two alternatives is needed. -/
theorem pair_scalar {z h b : ℝ} (hz : 0 ≤ z) (hh : 0 < h)
    {ψ : ℝ × ℝ → ℝ} (hm : Measurable ψ) (hr : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hs : Scalar.power ψ 0 b ≤ 1 - miss z 0) :
    2 * miss z h ≤ (1 - Scalar.power ψ h b) + (1 - Scalar.power ψ (-h) b) := by
  rw [← cutoff_power z 0 b] at hs
  by_cases he : ψ =ᵐ[volume] Scalar.cutoff z
  · have ht (s : ℝ) : Scalar.power ψ s b = 1 - miss z s := by
      rw [← cutoff_power z s b]
      have hac : Scalar.law s b ≪ volume := by
        rw [Scalar.law, Measure.volume_eq_prod]
        exact (gaussianReal_absolutelyContinuous _ one_ne_zero).prod
          (gaussianReal_absolutelyContinuous _ one_ne_zero)
      exact integral_congr_ae (hac.ae_le he)
    rw [ht h, ht (-h), miss_even]
    linarith
  · have hl := Scalar.strict_mixture_loss hh hz b hm hr hs he
    rw [cutoff_power, cutoff_power, miss_even] at hl
    linarith

section Ancillary

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  {f : ℝ × Ω → ℝ}

private def average (ψ : ℝ × Ω → ℝ) (x : ℝ × ℝ) : ℝ := ∫ y, ψ (x.1, y) ∂ν

private theorem average_power (hm : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (s : ℝ) :
    Scalar.power (average ν f) s 0 = ∫ x, f x ∂(gaussianReal s 1).prod ν := by
  have hi : Integrable f ((gaussianReal s 1).prod ν) := by
    apply (integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1, norm_one]
    exact (hr x).2
  have he : average ν f = fun x : ℝ × ℝ => (∫ y, f (x.1, y) ∂ν) * 1 :=
    funext (fun _ => (mul_one _).symm)
  rw [Scalar.power, Scalar.law, he, integral_prod_mul (fun s => ∫ y, f (s, y) ∂ν)
    (fun _ : ℝ => (1 : ℝ)), integral_prod f hi]
  simp

/-- Finite-shift lower bound in `sec:firstproof`, in the orthonormal
coordinates whose first component is u'S. The remaining observations
can have any common independent law ν at the null and the two shifts.
The competing test may use all observations and may randomize. -/
theorem paired_miss {z h : ℝ} (hz : 0 ≤ z) (hh : 0 < h)
    (hm : Measurable f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hs : (∫ x, f x ∂(gaussianReal 0 1).prod ν) ≤ 1 - miss z 0) :
    2 * miss z h ≤ (1 - ∫ x, f x ∂(gaussianReal h 1).prod ν) +
      (1 - ∫ x, f x ∂(gaussianReal (-h) 1).prod ν) := by
  have hav : Measurable (average ν f) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.comp measurable_fst
  have hbound (x) : average ν f x ∈ Icc (0 : ℝ) 1 := by
    have hi : Integrable (fun y => f (x.1, y)) ν := by
      apply (integrable_const (1 : ℝ)).mono
        ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      apply ae_of_all
      intro y
      change ‖f (x.1, y)‖ ≤ ‖(1 : ℝ)‖
      rw [Real.norm_eq_abs, abs_of_nonneg (hr _).1, norm_one]
      exact (hr _).2
    refine ⟨integral_nonneg (fun y => (hr _).1), ?_⟩
    have hle := integral_mono hi (integrable_const (1 : ℝ)) (fun y => (hr (x.1, y)).2)
    simpa [average] using hle
  rw [← average_power ν hm hr] at hs
  rw [← average_power ν hm hr, ← average_power ν hm hr]
  exact pair_scalar hz hh hav hbound hs

end Ancillary

/-- Local coefficient density in `sec:firstproof`. Extend the density
on |s| < ε by zero outside the band. No tail restriction on the original
distribution over coefficients is needed. -/
structure LocalDensity (p : ℝ → ℝ) (B : ℝ) : Prop where
  measurable : Measurable p
  integrable : Integrable p volume
  bounded : ∀ s, p s ∈ Icc (0 : ℝ) B
  continuous : ContinuousAt p 0

variable {p : ℝ → ℝ} {B z R : ℝ}

/-- Smaller of the two density weights in `sec:firstproof`. -/
def lesser (p : ℝ → ℝ) (R h : ℝ) : ℝ := min (p (h / R)) (p (-h / R))

/-- The finite-R lower bound in `prop:firstorder`, with the local
density extended by zero off the band. -/
def pairBound (z : ℝ) (p : ℝ → ℝ) (R : ℝ) : ℝ :=
  2 * ∫ h in Ioi (0 : ℝ), miss z h * lesser p R h

private theorem lesser_meas (hp : LocalDensity p B) (R : ℝ) :
    Measurable (lesser p R) :=
  (hp.measurable.comp (measurable_id.div_const R)).min
    (hp.measurable.comp (measurable_id.neg.div_const R))

private theorem lesser_norm (hp : LocalDensity p B) (R h : ℝ) : ‖lesser p R h‖ ≤ B := by
  rw [lesser, Real.norm_eq_abs, abs_of_nonneg (le_min (hp.bounded _).1 (hp.bounded _).1)]
  exact (min_le_left _ _).trans (hp.bounded _).2

private theorem pair_pointwise {x y p₁ p₂ m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (hp : 0 < p₁ → 0 < p₂ → 2 * m ≤ x + y) :
    2 * (m * min p₁ p₂) ≤ x * p₁ + y * p₂ := by
  have hn := add_nonneg (mul_nonneg hx h₁) (mul_nonneg hy h₂)
  rcases h₁.eq_or_lt with h | h
  · simpa [← h, min_eq_left h₂] using hn
  rcases h₂.eq_or_lt with g | g
  · simpa [← g, min_eq_right h₁] using hn
  rw [← mul_assoc]
  calc
    _ ≤ (x + y) * min p₁ p₂ :=
      mul_le_mul_of_nonneg_right (hp h g) (le_min h₁ h₂)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hx)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hy)

private theorem local_integral_lower (hp : LocalDensity p B) (hR : 0 < R)
    (A : ℝ → ℝ) (ha : Measurable A) (hab : ∀ h, A h ∈ Icc (0 : ℝ) 1)
    (hpair : ∀ h, 0 < h → 0 < p (h / R) → 0 < p (-h / R) →
      2 * miss z h ≤ A h + A (-h)) :
    pairBound z p R ≤ ∫ h, A h * p (h / R) := by
  let f (h : ℝ) := A h * p (h / R)
  have hi : Integrable f volume := by
    apply (hp.integrable.comp_div hR.ne').bdd_mul (c := 1) ha.aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hab x).1]
      exact (hab x).2)
  have he : (∫ h, f h) = ∫ h in Ioi (0 : ℝ), f h + f (-h) := by
    rw [integral_add hi.restrict hi.comp_neg.restrict, integral_comp_neg_Ioi,
      neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]
  change pairBound z p R ≤ ∫ h, f h
  rw [he, pairBound, ← integral_const_mul]
  have hm := (miss_integrable z).mul_bdd (lesser_meas hp R).aestronglyMeasurable
    (ae_of_all _ (lesser_norm hp R))
  apply integral_mono_ae ((hm.const_mul 2).restrict) ((hi.add hi.comp_neg).restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  exact pair_pointwise (hab h).1 (hab (-h)).1
    (hp.bounded (h / R)).1 (hp.bounded (-h / R)).1 (hpair h hh)

private theorem change_scale (hR : 0 < R) (A p : ℝ → ℝ) :
    (∫ h, A h * p (h / R)) = R * ∫ s, A (R * s) * p s := by
  have h := Measure.integral_comp_div (fun s => A (R * s) * p s) R
  simpa only [mul_div_cancel₀ _ hR.ne', abs_of_pos hR, smul_eq_mul] using h

/-- The lower bound for the infimum in `sec:firstproof` after averaging
the paired acceptance probabilities over u. A τ h is the acceptance
profile at shift h, and M τ includes the remaining mass outside the band.
No test need attain the infimum. -/
theorem finite_lower {T : Type*} [Nonempty T] (hp : LocalDensity p B) (hR : 0 < R)
    (A : T → ℝ → ℝ) (M : T → ℝ) (ha : ∀ τ, Measurable (A τ))
    (hab : ∀ τ h, A τ h ∈ Icc (0 : ℝ) 1)
    (hpair : ∀ τ h, 0 < h → 0 < p (h / R) → 0 < p (-h / R) →
      2 * miss z h ≤ A τ h + A τ (-h))
    (hband : ∀ τ, (∫ s, A τ (R * s) * p s) ≤ M τ) :
    pairBound z p R ≤ R * ⨅ τ, M τ := by
  apply (div_le_iff₀' hR).mp
  apply le_ciInf
  intro τ
  rw [div_le_iff₀' hR]
  have hl := local_integral_lower hp hR (A τ) (ha τ) (hab τ) (hpair τ)
  rw [change_scale hR] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (hband τ) hR.le)

private theorem lesser_limit (hp : LocalDensity p B) (h : ℝ) :
    Tendsto (fun R => lesser p R h) atTop (𝓝 (p 0)) := by
  have ht (x : ℝ) : Tendsto (fun R : ℝ => p (x / R)) atTop (𝓝 (p 0)) :=
    hp.continuous.tendsto.comp (tendsto_id.const_div_atTop x)
  simpa only [lesser, min_self] using (ht h).min (ht (-h))

/-- Limit of the finite-R lower bound in `prop:firstorder`. -/
theorem pairBound_limit (hp : LocalDensity p B) (hz : 0 ≤ z) :
    Tendsto (pairBound z p) atTop (𝓝 (2 * z * p 0)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (R h : ℝ) := miss z h * lesser p R h
  have hi : Integrable (miss z) μ := (miss_integrable z).restrict
  have ht : Tendsto (fun R => ∫ h, F R h ∂μ) atTop (𝓝 (∫ h, miss z h * p 0 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun h => miss z h * B)
    · exact Eventually.of_forall (fun R =>
        hi.aestronglyMeasurable.mul (lesser_meas hp R).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro R
      apply ae_of_all
      intro h
      change ‖miss z h * lesser p R h‖ ≤ miss z h * B
      rw [norm_mul, Real.norm_eq_abs (miss z h), abs_of_nonneg (miss_nonneg z h)]
      exact mul_le_mul_of_nonneg_left (lesser_norm hp R h) (miss_nonneg z h)
    · exact hi.mul_const _
    · exact ae_of_all _ (fun h => (lesser_limit hp h).const_mul (miss z h))
  rw [integral_mul_const] at ht
  have hm : (∫ h, miss z h ∂μ) = z := integral_positive_half hz
  rw [hm] at ht
  rw [mul_assoc]
  exact ht.const_mul 2

/-- The dominated convergence step for the central band in
`sec:firstproof`. The acceptance profile has a Gaussian envelope in h
and converges at every fixed h to that of the known-direction rule. -/
theorem central_limit (hp : LocalDensity p B) (hz : 0 ≤ z)
    {C γ : ℝ} (hγ : 0 < γ) (A : ℝ → ℝ → ℝ)
    (ha : ∀ R, 0 < R → Measurable (A R))
    (hb : ∀ R, 0 < R → ∀ h, ‖A R h‖ ≤ C * Real.exp (-γ * h ^ 2))
    (hlim : ∀ h, Tendsto (fun R => A R h) atTop (𝓝 (miss z h))) :
    Tendsto (fun R => R * ∫ s, A R (R * s) * p s) atTop (𝓝 (2 * z * p 0)) := by
  have ht : Tendsto (fun R => ∫ h, A R h * p (h / R)) atTop (𝓝 (∫ h, miss z h * p 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun h => C * Real.exp (-γ * h ^ 2) * B)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact ((ha R hR).mul (hp.measurable.comp (measurable_id.div_const R))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      apply ae_of_all
      intro h
      change ‖A R h * p (h / R)‖ ≤ C * Real.exp (-γ * h ^ 2) * B
      rw [norm_mul, Real.norm_eq_abs (p _), abs_of_nonneg (hp.bounded _).1]
      exact mul_le_mul (hb R hR h) (hp.bounded _).2 (hp.bounded _).1
        ((norm_nonneg _).trans (hb R hR h))
    · exact ((integrable_exp_neg_mul_sq hγ).const_mul C).mul_const B
    · exact ae_of_all _ (fun h =>
        (hlim h).mul (hp.continuous.tendsto.comp (tendsto_id.const_div_atTop h)))
  rw [integral_mul_const, integral_miss hz] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact change_scale hR _ _

/-- The contribution away from the local band in `sec:firstproof`
vanishes at the R scale. Here d represents γ ε². -/
theorem tail_vanishes {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) :
    Tendsto (fun R : ℝ => R * (C * Real.exp (-d * R ^ 2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => (C / d) * ((d * R) ^ 1 * Real.exp (-(d * R))))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hd)).const_mul (C / d)
    simpa only [Function.comp_def, id_eq, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact mul_nonneg hR (mul_nonneg hC (Real.exp_pos _).le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hpow : R ≤ R ^ 2 := by nlinarith
    have he := Real.exp_le_exp.mpr
      (show -d * R ^ 2 ≤ -(d * R) by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hpow hd.le))
    calc
      _ ≤ R * (C * Real.exp (-(d * R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC) (zero_le_one.trans hR)
      _ = _ := by
        rw [pow_one, ← mul_assoc (C / d), ← mul_assoc (C / d) d R, div_mul_cancel₀ _ hd.ne']
        ring

/-- The integrated comparison in `prop:firstorder`. Once the local
density, paired errors, pointwise CLRT limit and Gaussian bounds have
been obtained in the experiment, the same leading constant follows
for the CLRT and the infimum over a class of tests T. -/
theorem first_order {T : Type*} (φ : T) (hp : LocalDensity p B) (hz : 0 ≤ z)
    (A : T → ℝ → ℝ → ℝ) (M : T → ℝ → ℝ)
    (ha : ∀ τ R, 0 < R → Measurable (A τ R))
    (hab : ∀ τ R, 0 < R → ∀ h, A τ R h ∈ Icc (0 : ℝ) 1)
    (hpair : ∀ τ R, 0 < R → ∀ h, 0 < h → 0 < p (h / R) → 0 < p (-h / R) →
      2 * miss z h ≤ A τ R h + A τ R (-h))
    (hband : ∀ τ R, 0 < R → (∫ s, A τ R (R * s) * p s) ≤ M τ R)
    {C γ d : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hd : 0 < d)
    (hb : ∀ R, 0 < R → ∀ h, ‖A φ R h‖ ≤ C * Real.exp (-γ * h ^ 2))
    (hlim : ∀ h, Tendsto (fun R => A φ R h) atTop (𝓝 (miss z h)))
    (htail : ∀ R, 0 < R → M φ R ≤ (∫ s, A φ R (R * s) * p s) + C * Real.exp (-d * R ^ 2)) :
    Tendsto (fun R => R * M φ R) atTop (𝓝 (2 * z * p 0)) ∧
    Tendsto (fun R => R * ⨅ τ, M τ R) atTop (𝓝 (2 * z * p 0)) := by
  have : Nonempty T := ⟨φ⟩
  have hl := pairBound_limit hp hz
  have hc := central_limit hp hz hγ (A φ) (ha φ) hb hlim
  have hu := hc.add (tail_vanishes hC hd)
  rw [add_zero] at hu
  have hφ : Tendsto (fun R => R * M φ R) atTop (𝓝 (2 * z * p 0)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact mul_le_mul_of_nonneg_left (hband φ R hR) hR.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (htail R hR) hR.le
  refine ⟨hφ, tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hφ ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact finite_lower hp hR (fun τ => A τ R) (fun τ => M τ R)
      (fun τ => ha τ R hR) (fun τ => hab τ R hR) (fun τ => hpair τ R hR)
      (fun τ => hband τ R hR)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hnn (τ : T) : 0 ≤ M τ R := by
      apply le_trans _ (hband τ R hR)
      exact integral_nonneg (fun s => mul_nonneg (hab τ R hR _).1 (hp.bounded s).1)
    have hbd : BddBelow (range (fun τ => M τ R)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨τ, rfl⟩
      exact hnn τ
    exact mul_le_mul_of_nonneg_left (ciInf_le hbd φ) hR.le

/-- Standardized S mean divided by joint signal length, as a function
of the structural coefficient in `sec:firstproof`. -/
def signal (r₁ r₂ r₃ β₀ β : ℝ) : ℝ :=
  r₁ * (β - β₀) / Real.sqrt ((r₁ * (β - β₀)) ^ 2 + (r₂ + r₃ * (β - β₀)) ^ 2)

/-- The derivative determining the local density in `prop:firstorder`. -/
theorem signal_derivative (r₁ r₂ r₃ β₀ : ℝ) (h₂ : r₂ ≠ 0) :
    HasDerivAt (signal r₁ r₂ r₃ β₀) (r₁ / |r₂|) β₀ := by
  have hd := (hasDerivAt_id' β₀).sub_const β₀
  have h₁ := hd.const_mul r₁
  have h₃ := (hd.const_mul r₃).const_add r₂
  have hpow := (h₁.pow 2).add (h₃.pow 2)
  have hsq := hpow.sqrt (by simp [h₂])
  have he := h₁.div hsq (by simp [Real.sqrt_sq_eq_abs, h₂])
  have hr : |r₂| ≠ 0 := abs_ne_zero.mpr h₂
  have hratio : r₁ * |r₂| / |r₂| ^ 2 = r₁ / |r₂| := by field_simp
  unfold signal
  simpa only [Pi.div_def, Pi.add_apply, Pi.pow_apply, sub_self, mul_zero, zero_pow
    (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero, Real.sqrt_sq_eq_abs,
    mul_one, zero_mul, sub_zero, hratio] using he

/-- Evaluating the local change-of-variable density at zero as in
`sec:firstproof`. Here β is a continuous local inverse of the normalized
mean map, and w is the original coefficient density. -/
theorem local_jacobian (r₁ r₂ r₃ β₀ : ℝ) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0)
    (β w : ℝ → ℝ) (hc : ContinuousAt β 0) (hβ : β 0 = β₀)
    (hinv : ∀ᶠ s in 𝓝 (0 : ℝ), signal r₁ r₂ r₃ β₀ (β s) = s) :
    |deriv β 0| * w (β 0) = |r₂ / r₁| * w β₀ := by
  have hd : HasDerivAt (signal r₁ r₂ r₃ β₀) (r₁ / |r₂|) (β 0) := by
    rw [hβ]
    exact signal_derivative _ _ _ _ h₂
  have hg := HasDerivAt.of_local_left_inverse hc hd
    (div_ne_zero h₁ (abs_ne_zero.mpr h₂)) hinv
  rw [hg.deriv, inv_div, abs_div, abs_abs, abs_div, hβ]

/-- The type II error ratio and the rescaled error reduction after
`prop:firstorder`. Any fixed improvement, or any sequence of improvements
indexed by R, lies between the same two bounds. -/
theorem relative_error {M I J : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hM : Tendsto (fun R => R * M R) atTop (𝓝 L))
    (hI : Tendsto (fun R => R * I R) atTop (𝓝 L))
    (hJ : ∀ᶠ R in atTop, I R ≤ J R ∧ J R ≤ M R) :
    Tendsto (fun R => J R / M R) atTop (𝓝 1) ∧
      Tendsto (fun R => R * (M R - J R)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R => R * J R) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hI hM ?_ ?_
    · filter_upwards [hJ, eventually_gt_atTop (0 : ℝ)] with R hj hR
      exact mul_le_mul_of_nonneg_left hj.1 hR.le
    · filter_upwards [hJ, eventually_gt_atTop (0 : ℝ)] with R hj hR
      exact mul_le_mul_of_nonneg_left hj.2 hR.le
  constructor
  · have he := ht.div hM hL.ne'
    rw [div_self hL.ne'] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_div_mul_left _ _ hR.ne'
  · simpa only [Pi.sub_def, sub_self, mul_sub] using hM.sub ht

end CLRT.FirstOrder
end
