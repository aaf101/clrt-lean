module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Inverting jointly measurable tests

For `cor:inversion` and `cor:setsrate`, an acceptance relation E is a
measurable subset of the product of the data and candidate spaces.
The candidate measure can be Lebesgue measure, its restriction to a
bounded interval or angular measure on a half-circle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Real

namespace CLRT.Inversion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ν : Measure ℝ} {E F : Set (Ω × ℝ)}

/-- Realized confidence set in `cor:inversion`. -/
def candidates (E : Set (Ω × ℝ)) (x : Ω) : Set ℝ := Prod.mk x ⁻¹' E

/-- Data event where candidate b is accepted in `cor:inversion`. -/
def accepted (E : Set (Ω × ℝ)) (b : ℝ) : Set Ω := (fun x => (x, b)) ⁻¹' E

/-- Candidate inclusion probability in `cor:inversion`. -/
def inclusion (μ : Measure Ω) (E : Set (Ω × ℝ)) (b : ℝ) : ℝ := μ.real (accepted E b)

/-- Expected length in the extended nonnegative reals, needed for the
infinite-length conclusion in `cor:inversion`. -/
def expected (μ : Measure Ω) (ν : Measure ℝ) (E : Set (Ω × ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ν (candidates E x) ∂μ

/-- Real-valued expected length for finite candidate measures, as in
`cor:setsrate`. -/
def length (μ : Measure Ω) (ν : Measure ℝ) (E : Set (Ω × ℝ)) : ℝ :=
  (expected μ ν E).toReal

private theorem length_eq_measure [SFinite ν] (μ : Measure Ω) (hE : MeasurableSet E) :
    length μ ν E = (μ.prod ν).real E := by
  rw [length, Measure.real_def, Measure.prod_apply hE]
  rfl

variable [IsProbabilityMeasure μ]

/-- Tonelli's equality in `cor:inversion`, valid even on the full line. -/
theorem tonelli [SFinite ν] (hE : MeasurableSet E) :
    expected μ ν E = ∫⁻ b, μ (accepted E b) ∂ν := by
  unfold expected candidates accepted
  rw [← Measure.prod_apply hE, Measure.prod_apply_symm hE]

/-- Coverage under the true law follows immediately from size at
the true coefficient in `cor:inversion`. -/
theorem coverage {α β : ℝ} (hE : MeasurableSet E)
    (hs : μ.real (accepted E β)ᶜ = α) : μ.real {x | β ∈ candidates E x} = 1 - α := by
  have hm : MeasurableSet (accepted E β) := measurable_prodMk_right hE
  rw [measureReal_compl hm, probReal_univ] at hs
  change μ.real (accepted E β) = _
  rw [← hs, sub_sub_cancel]

omit [IsProbabilityMeasure μ] in
/-- For a restriction to I, the length in `cor:inversion` is that of
the intersection with I. -/
theorem restricted_expected (I : Set ℝ) (hE : MeasurableSet E) :
    expected μ (volume.restrict I) E = ∫⁻ x, volume (candidates E x ∩ I) ∂μ := by
  apply lintegral_congr_ae
  apply ae_of_all
  intro x
  exact Measure.restrict_apply (measurable_prodMk_left hE)

section Finite

variable [IsFiniteMeasure ν]

/-- On finite candidate domains `cor:inversion` integrates real
inclusion probabilities. -/
theorem length_integral (hE : MeasurableSet E) :
    length μ ν E = ∫ b, inclusion μ E b ∂ν := by
  rw [length, tonelli hE]
  exact (integral_toReal
    (measurable_measure_prodMk_right (μ := μ) hE).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))).symm

private theorem integrable_inclusion (hE : MeasurableSet E) :
    Integrable (inclusion μ E) ν := by
  have hm : Measurable (inclusion μ E) :=
    (measurable_measure_prodMk_right (μ := μ) hE).ennreal_toReal
  apply (integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
  apply ae_of_all
  intro b
  rw [inclusion, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_one]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Reduction in expected length equals integrated power gain, the
identity used by `cor:inversion` and `cor:setsrate`. Here F is the new
confidence set and E is the original set. -/
theorem gain_integral (hE : MeasurableSet E) (hF : MeasurableSet F) :
    length μ ν E - length μ ν F =
      ∫ b, μ.real (accepted F b)ᶜ - μ.real (accepted E b)ᶜ ∂ν := by
  rw [length_integral hE, length_integral hF,
    ← integral_sub (integrable_inclusion hE) (integrable_inclusion hF)]
  apply integral_congr_ae
  apply ae_of_all
  intro b
  change μ.real (accepted E b) - μ.real (accepted F b) =
    μ.real (accepted F b)ᶜ - μ.real (accepted E b)ᶜ
  have he : MeasurableSet (accepted E b) := measurable_prodMk_right hE
  have hf : MeasurableSet (accepted F b) := measurable_prodMk_right hF
  rw [measureReal_compl he, measureReal_compl hf]
  ring

/-- Constant inclusion probability at zero first stage gives the same
expected length to every such rule in `cor:inversion`. -/
theorem constant_length (hE : MeasurableSet E) {α : ℝ}
    (hs : ∀ b, μ.real (accepted E b)ᶜ = α) :
    length μ ν E = ν.real univ * (1 - α) := by
  have he : inclusion μ E = fun _ => 1 - α :=
    funext (fun b => coverage hE (hs b))
  rw [length_integral hE, he, integral_const, smul_eq_mul]

/-- Strict length improvement in `cor:inversion` under any finite,
nonzero, atomless candidate measure. It can omit the true coefficient. -/
theorem strict_length [NeZero ν] [NullSingletonClass ν] (hE : MeasurableSet E)
    (hF : MeasurableSet F) (β : ℝ)
    (hpow : ∀ b, b ≠ β → μ.real (accepted E b)ᶜ < μ.real (accepted F b)ᶜ) :
    length μ ν F < length μ ν E := by
  have hne : ∀ᵐ b ∂ν, b ≠ β := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact measure_singleton β
  have hlt : ∀ᵐ b ∂ν, 0 < inclusion μ E b - inclusion μ F b := by
    filter_upwards [hne] with b hb
    have h := hpow b hb
    have he : MeasurableSet (accepted E b) := measurable_prodMk_right hE
    have hf : MeasurableSet (accepted F b) := measurable_prodMk_right hF
    rw [measureReal_compl he, measureReal_compl hf] at h
    exact sub_pos.mpr (sub_lt_sub_iff_left _ |>.mp h)
  have hi : Integrable (fun b => inclusion μ E b - inclusion μ F b) ν :=
    (integrable_inclusion hE).sub (integrable_inclusion hF)
  have hn : 0 ≤ᵐ[ν] fun b => inclusion μ E b - inclusion μ F b :=
    hlt.mono (fun _ h => h.le)
  rw [length_integral hE, length_integral hF, ← sub_pos,
    ← integral_sub (integrable_inclusion hE) (integrable_inclusion hF)]
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hzero
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzero.symm
  obtain ⟨b, hb, h⟩ := (hlt.and he).exists
  exact hb.ne' h

/-- Interval version of `cor:inversion`. Finite positive Lebesgue
measure suffices, so the argument also covers other measurable sets. -/
theorem strict_interval (I : Set ℝ) (hI : 0 < volume I) (hfin : volume I < ∞)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (β : ℝ)
    (hpow : ∀ b, b ≠ β → μ.real (accepted E b)ᶜ < μ.real (accepted F b)ᶜ) :
    length μ (volume.restrict I) F < length μ (volume.restrict I) E := by
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : NeZero (volume.restrict I) := by
    refine ⟨fun h => hI.ne' ?_⟩
    rw [← Measure.restrict_apply_univ, h]
    rfl
  exact strict_length hE hF β hpow

/-- Net and total changes in the two displays preceding `cor:setsrate`.
Nesting of the realized confidence sets is unnecessary. -/
theorem removed_added (hE : MeasurableSet E) (hF : MeasurableSet F) :
    length μ ν E - length μ ν F = length μ ν (E \ F) - length μ ν (F \ E) ∧
    length μ ν (symmDiff F E) = length μ ν (E \ F) + length μ ν (F \ E) := by
  rw [length_eq_measure μ hE, length_eq_measure μ hF, length_eq_measure μ (hE.diff hF),
    length_eq_measure μ (hF.diff hE), length_eq_measure μ (hF.symmDiff hE)]
  constructor
  · have he := measureReal_sdiff_add_inter (μ := μ.prod ν) (s := E) hF
    have hf := measureReal_sdiff_add_inter (μ := μ.prod ν) (s := F) hE
    rw [inter_comm F E] at hf
    linarith
  · have hd : Disjoint (F \ E) (E \ F) :=
      disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.1)
    rw [Set.symmDiff_def, measureReal_union hd (hE.diff hF), add_comm]

/-- Expected symmetric difference equals integrated disagreement
probability, the second identity used by `cor:setsrate`. -/
theorem disagreement_integral (hE : MeasurableSet E) (hF : MeasurableSet F) :
    length μ ν (symmDiff F E) =
      ∫ b, μ.real (symmDiff (accepted F b) (accepted E b)) ∂ν := by
  rw [length_integral (hF.symmDiff hE)]
  rfl

/-- Both upper bounds in `cor:setsrate`, for any finite candidate
measure ν and uniform upper bound D on disagreement. -/
theorem disagreement_bound (hE : MeasurableSet E) (hF : MeasurableSet F)
    {D : ℝ} (hd : ∀ b, μ.real (symmDiff (accepted F b) (accepted E b)) ≤ D) :
    length μ ν (symmDiff F E) ≤ ν.real univ * D := by
  rw [length_integral (hF.symmDiff hE), ← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_inclusion (hF.symmDiff hE)) (integrable_const D) hd

end Finite

/-- Arc measure for line directions in `cor:inversion`, parameterized by
one half-open period. -/
def arc : Measure ℝ := volume.restrict (Ioc (0 : ℝ) π)

instance : IsFiniteMeasure arc := by
  unfold arc
  infer_instance

private theorem arc_mass : arc.real univ = π := by
  rw [arc, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The angular factor in the bound of `cor:inversion`. -/
theorem integral_sine_sq : (∫ θ, Real.sin θ ^ 2 ∂arc) = π / 2 := by
  rw [arc, ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin_sq]
  simp

/-- Strict expected arc-length reduction in `cor:inversion` obtained by
integrating `eq:gain` with a² = R² sin² θ. -/
theorem arc_reduction (hE : MeasurableSet E) (hF : MeasurableSet F)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hg : ∀ θ ∈ Ioc (0 : ℝ) π, δ * (R * Real.sin θ) ^ 2 * Real.exp (-(R ^ 2) / 2) ≤
      μ.real (accepted F θ)ᶜ - μ.real (accepted E θ)ᶜ) :
    0 < π / 2 * δ * R ^ 2 * Real.exp (-(R ^ 2) / 2) ∧
    π / 2 * δ * R ^ 2 * Real.exp (-(R ^ 2) / 2) ≤ length μ arc E - length μ arc F := by
  let C := δ * R ^ 2 * Real.exp (-(R ^ 2) / 2)
  have hi : Integrable (fun θ => Real.sin θ ^ 2) arc :=
    (Real.continuous_sin.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle : ∀ᵐ θ ∂arc, C * Real.sin θ ^ 2 ≤ inclusion μ E θ - inclusion μ F θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have h := hg θ hθ
    have he : MeasurableSet (accepted E θ) := measurable_prodMk_right hE
    have hf : MeasurableSet (accepted F θ) := measurable_prodMk_right hF
    rw [measureReal_compl he, measureReal_compl hf] at h
    unfold C inclusion
    linarith only [h]
  constructor
  · exact mul_pos (mul_pos (mul_pos (half_pos Real.pi_pos) hδ) (sq_pos_of_pos hR))
      (Real.exp_pos _)
  · rw [length_integral hE, length_integral hF,
      ← integral_sub (integrable_inclusion hE) (integrable_inclusion hF)]
    have h := integral_mono_ae (hi.const_mul C)
      ((integrable_inclusion hE).sub (integrable_inclusion hF)) hle
    rw [integral_const_mul, integral_sine_sq] at h
    simp only [C, Pi.sub_apply] at h
    linarith only [h]

/-- Common expected arc length at zero signal in `cor:inversion`. -/
theorem zero_signal_arc (hE : MeasurableSet E) {α : ℝ}
    (hs : ∀ θ, μ.real (accepted E θ)ᶜ = α) :
    length μ arc E = π * (1 - α) := by
  rw [constant_length hE hs, arc_mass]

/-- The interval and arc upper bounds in `cor:setsrate`. -/
theorem interval_arc_bounds (I : Set ℝ) (hI : volume I < ∞)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    {D : ℝ} (hd : ∀ b, μ.real (symmDiff (accepted F b) (accepted E b)) ≤ D) :
    length μ (volume.restrict I) (symmDiff F E) ≤ volume.real I * D ∧
    length μ arc (symmDiff F E) ≤ π * D := by
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  constructor
  · have h := disagreement_bound (ν := volume.restrict I) hE hF hd
    rwa [Measure.real_def, Measure.restrict_apply_univ] at h
  · rw [← arc_mass]
    exact disagreement_bound hE hF hd

private theorem event_second_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set Ω) (f : Ω → ℝ) (hi : Integrable f μ)
    (hi₂ : Integrable (fun x => f x ^ 2) μ)
    {M d : ℝ} (hM : 0 < M) (hm : (∫ x, f x ^ 2 ∂μ) = M)
    (hd : (∫ x in S, f x ∂μ) = d) :
    d ^ 2 / M ≤ μ.real S := by
  have hle : (∫ x in S, (2 * d * M) * f x ∂μ) ≤
      ∫ x in S, d ^ 2 * f x ^ 2 + M ^ 2 ∂μ := by
    apply integral_mono (hi.restrict.const_mul _)
      ((hi₂.restrict.const_mul _).add (integrable_const _))
    intro x
    change (2 * d * M) * f x ≤ d ^ 2 * f x ^ 2 + M ^ 2
    linarith only [sq_nonneg (d * f x - M)]
  rw [integral_const_mul, hd, integral_add (hi₂.restrict.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hle
  have hsq : (∫ x in S, f x ^ 2 ∂μ) ≤ M :=
    (setIntegral_le_integral hi₂ (ae_of_all _ (fun _ => sq_nonneg _))).trans_eq hm
  rw [div_le_iff₀ hM]
  apply (mul_le_mul_iff_left₀ hM).mp
  linarith only [hle, mul_le_mul_of_nonneg_left hsq (sq_nonneg d)]

/-- Cauchy–Schwarz bound on inclusion in `sec:setproof`. Here Λ is
the common zero-signal likelihood ratio relative to the true law,
and its second moment is exp(R²). -/
theorem inclusion_lower (Λ : Ω → ℝ) (hi : Integrable Λ μ)
    (hi₂ : Integrable (fun x => Λ x ^ 2) μ) {R α : ℝ}
    (hm : (∫ x, Λ x ^ 2 ∂μ) = Real.exp (R ^ 2))
    (hc : ∀ b, (∫ x in accepted E b, Λ x ∂μ) = 1 - α) (b : ℝ) :
    (1 - α) ^ 2 * Real.exp (-(R ^ 2)) ≤ inclusion μ E b := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact event_second_moment μ (accepted E b) Λ hi hi₂ (Real.exp_pos _) hm (hc b)

/-- Infinite expected length on the full real line in `cor:inversion`
under any strictly positive uniform inclusion bound. This uses the
extended nonnegative expectation, so no integrability is presumed. -/
theorem infinite_expected (hE : MeasurableSet E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ b, c ≤ inclusion μ E b) : expected μ volume E = ∞ := by
  rw [tonelli hE]
  have h : (∫⁻ _ : ℝ, ENNReal.ofReal c) ≤ ∫⁻ b, μ (accepted E b) := by
    apply lintegral_mono
    intro b
    exact (ENNReal.ofReal_le_of_le_toReal (hb b))
  rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at h
  exact top_unique h

open ProbabilityTheory

/-- Likelihood ratio in `sec:setproof` given a standardized Gaussian
projection X of the noise onto the true mean direction. -/
def likelihood (R : ℝ) (X : Ω → ℝ) (x : Ω) : ℝ :=
  Real.exp (-(R ^ 2) / 2) * Real.exp (-R * X x)

omit [IsProbabilityMeasure μ] in
private theorem exp_moment {X : Ω → ℝ} (hx : MeasurePreserving X μ (gaussianReal 0 1))
    (s : ℝ) : (∫ x, Real.exp (s * X x) ∂μ) = Real.exp (s ^ 2 / 2) := by
  have hm : Measurable (fun y : ℝ => Real.exp (s * y)) := by fun_prop
  rw [← integral_map hx.measurable.aemeasurable hm.aestronglyMeasurable, hx.map_eq]
  change mgf id (gaussianReal 0 1) s = _
  rw [mgf_id_gaussianReal]
  simp

omit [IsProbabilityMeasure μ] in
/-- Gaussian second-moment calculation for the common likelihood
ratio in `sec:setproof`. -/
theorem likelihood_moment {X : Ω → ℝ} (hx : MeasurePreserving X μ (gaussianReal 0 1))
    (R : ℝ) : Integrable (likelihood R X) μ ∧
    Integrable (fun x => likelihood R X x ^ 2) μ ∧
    (∫ x, likelihood R X x ^ 2 ∂μ) = Real.exp (R ^ 2) := by
  have hi (s : ℝ) : Integrable (fun x => Real.exp (s * X x)) μ :=
    hx.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal s)
  refine ⟨(hi (-R)).const_mul _, ?_⟩
  have he : (fun x => likelihood R X x ^ 2) =
      fun x => Real.exp (-(R ^ 2)) * Real.exp ((-2 * R) * X x) := by
    funext x
    unfold likelihood
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  rw [he]
  refine ⟨(hi _).const_mul _, ?_⟩
  rw [integral_const_mul, exp_moment hx, ← Real.exp_add]
  ring_nf

/-- Infinite expected length in `cor:inversion`, given the standardized
Gaussian projection and coverage under the common zero-signal law
written as a change of measure. Applies to either acceptance relation. -/
theorem gaussian_infinite (hE : MeasurableSet E) {α R : ℝ} (hα : α < 1)
    {X : Ω → ℝ} (hx : MeasurePreserving X μ (gaussianReal 0 1))
    (hc : ∀ b, (∫ x in accepted E b, likelihood R X x ∂μ) = 1 - α) :
    expected μ volume E = ∞ := by
  obtain ⟨hi, hi₂, hm⟩ := likelihood_moment hx R
  exact infinite_expected hE (mul_pos (sq_pos_of_pos (sub_pos.mpr hα)) (Real.exp_pos _))
    (inclusion_lower (likelihood R X) hi hi₂ hm hc)

end CLRT.Inversion
end
