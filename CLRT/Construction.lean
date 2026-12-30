module

public import CLRT.Region
public import CLRT.Separation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace CLRT
open Rearrange

variable (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
  (μ : Measure ℝ) [IsProbabilityMeasure μ]

private theorem q_event_eq (ψ χ : Test Data)
    (h : ∀ y, (∫ x, χ.reject (y, x) ∂μ) = ∫ x, ψ.reject (y, x) ∂μ)
    (s : Set ℝ) : (∫ p in coordQ ⁻¹' s, χ.reject p ∂ν.prod μ) =
      ∫ p in coordQ ⁻¹' s, ψ.reject p ∂ν.prod μ := by
  have he : coordQ ⁻¹' s = (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) ×ˢ (univ : Set ℝ) := by
    ext p
    simp [coordQ]
  rw [he, setIntegral_prod _ (χ.integrable _).integrableOn,
    setIntegral_prod _ (ψ.integrable _).integrableOn]
  simp only [setIntegral_univ, h]

theorem coordQ_measurable : Measurable coordQ := measurable_fst.comp measurable_fst

/-- `sec:dual`. One nonrandomized rule in the original feasible set improves
every integrable weight increasing on each allowed upper interval. -/
theorem purify_calibrated [NullSingletonClass μ]
    (ht : StrictAntiOn (tail μ) (Ici 0)) {α ξ : ℝ} (hξ : 0 ≤ ξ)
    {φ : Test Data} (hb : φ.Binary) (ψ : Test Data)
    (hψ : ψ.reject ∈ calibratedTests (ν.prod μ) coordQ α (agreement ξ) φ.reject) :
    ∃ χ : Test Data, χ.Binary ∧
      χ.reject ∈ calibratedTests (ν.prod μ) coordQ α (agreement ξ) φ.reject ∧
      ∀ B : Data → ℝ, Integrable B (ν.prod μ) →
        (∀ y : ℝ × ℝ, ξ < y.1 →
          MonotoneOn (fun x => B (y, x)) (Ici (endpoint ξ y.1 y.2))) →
        (∫ p, ψ.reject p * B p ∂ν.prod μ) ≤ ∫ p, χ.reject p * B p ∂ν.prod μ := by
  have hA : MeasurableSet {y : ℝ × ℝ | ξ < y.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hanti : ∀ y ∈ {y : ℝ × ℝ | ξ < y.1},
      StrictAntiOn (tail μ) (Ici (endpoint ξ y.1 y.2)) :=
    fun y hy => ht.mono (Ici_subset_Ici.mpr (endpoint_nonneg hξ hy y.2))
  let χ := joint μ hA (endpoint_measurable ξ) ψ
  have he : EqOn χ.reject φ.reject (agreement ξ) := by
    rintro ⟨y, x⟩ hx
    exact (joint_agrees μ hA (endpoint_measurable ξ) ψ
      ((agreement_iff hξ y x).mp hx)).trans (hψ.2.2.1 hx)
  refine ⟨χ, ?_, ⟨χ.measurable, χ.bounds, he, ?_⟩, ?_⟩
  · apply joint_binary
    intro y x hx
    rw [hψ.2.2.1 ((agreement_iff hξ y x).mpr hx)]
    exact hb _
  · intro s hs
    exact (q_event_eq ν μ ψ χ (joint_size μ hA (endpoint_measurable ξ) ψ hanti) s).trans
      (hψ.2.2.2 s hs)
  · intro B hi hm
    exact joint_gain μ hA (endpoint_measurable ξ) ψ ν hanti hi hm

section Rescaling

variable (P : Measure Data) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem times_test (ψ : Test Data) {f : Data → ℝ} (hi : Integrable f P) :
    Integrable (fun p => ψ.reject p * f p) P := by
  refine hi.bdd_mul (c := 1) ψ.measurable.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ψ.bounds p).1]
  exact (ψ.bounds p).2

omit [IsProbabilityMeasure P] in
private theorem times_diff (ψ φ : Test Data) {f : Data → ℝ} (hi : Integrable f P) :
    Integrable (fun p => (ψ.reject p - φ.reject p) * f p) P := by
  simp only [sub_mul]
  exact (times_test P ψ hi).sub (times_test P φ hi)

private abbrev qSigma := MeasurableSpace.comap coordQ inferInstance

/-- `eq:objective`. Conditional size makes the subtracted term a zero
moment for every integrable measurable function of q. -/
theorem cancel_null_weight {α : ℝ} {D : Set Data} (ψ φ : Test Data)
    (hψ : ψ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (hφ : φ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (w : ℝ → ℝ) (hw : Measurable w) (hi : Integrable (w ∘ coordQ) P) :
    ∫ p, (ψ.reject p - φ.reject p) * w (coordQ p) ∂P = 0 := by
  have hm : qSigma ≤ (inferInstance : MeasurableSpace Data) := coordQ_measurable.comap_le
  let f := fun p => ψ.reject p - φ.reject p
  have hf : Integrable f P := (ψ.integrable P).sub (φ.integrable P)
  have he : (fun _ : Data => (0 : ℝ)) =ᵐ[P] P[f | qSigma] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
      (fun _ _ _ => (integrable_const _).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    rintro s ⟨u, hu, rfl⟩ _
    unfold f
    rw [integral_sub (ψ.integrable _) (φ.integrable _),
      hψ.2.2.2 u hu, hφ.2.2.2 u hu, sub_self, integral_zero]
  have hw' : Measurable[qSigma] (w ∘ coordQ) := hw.comp (Measurable.of_comap_le le_rfl)
  have hprod : Integrable (f * (w ∘ coordQ)) P := times_diff P ψ φ hi
  have h := condExp_mul_of_aestronglyMeasurable_right
    (hw'.stronglyMeasurable.aestronglyMeasurable (μ := P)) hprod hf
  change (∫ p, (f * (w ∘ coordQ)) p ∂P) = 0
  rw [← integral_condExp hm, integral_congr_ae h, integral_congr_ae
    (he.symm.mul (EventuallyEq.refl _ _))]
  simp

/-- `eq:objective`. Convert the integrated likelihood identity into the
rescaled power comparison used in the separation argument. -/
theorem rescaling_identity {α : ℝ} {D : Set Data} (ψ φ : Test Data)
    (hψ : ψ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (hφ : φ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (w : ℝ → ℝ) (hw : Measurable w) (hi : Integrable (w ∘ coordQ) P)
    (K : Data → ℝ) (hK : Integrable K P) (a b g : ℝ)
    (hg : g = Real.exp (-((a ^ 2 + b ^ 2) / 2)) *
      ∫ p, (ψ.reject p - φ.reject p) * K p ∂P) :
    Real.exp ((a ^ 2 + b ^ 2) / 2) / a ^ 2 * g =
      ∫ p, (ψ.reject p - φ.reject p) * ((K p - w (coordQ p)) / a ^ 2) ∂P := by
  simp only [← mul_div_assoc, mul_sub]
  have hJ : Integrable (fun p => (ψ.reject p - φ.reject p) * w (coordQ p)) P :=
    times_diff P ψ φ hi
  rw [integral_div, integral_sub (times_diff P ψ φ hK) hJ,
    cancel_null_weight P ψ φ hψ hφ w hw hi, sub_zero, hg, Real.exp_neg]
  have hpos := (Real.exp_pos ((a ^ 2 + b ^ 2) / 2)).ne'
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

end Rescaling

/-- Alternatives in `eq:objective`, including b=0, with no slope exclusion. -/
structure Alt where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 ≤ b

def K (F : ℝ → ℝ) (i : Alt) (p : Data) : ℝ :=
  kernel F i.a i.b (p.2 + p.1.2 ^ 2 / p.1.1) p.1.2 p.1.1

def nullK (F : ℝ → ℝ) (i : Alt) (q : ℝ) : ℝ := F (i.b ^ 2 * q)

def Bdiff (F : ℝ → ℝ) (i : Alt) (p : Data) : ℝ :=
  likelihoodDiff F i.a i.b p.1.1 p.1.2 p.2

/-- `sec:dual`. Difference of powers computed under the direction and sign
mixture, relative to the reference law P. -/
def kernelGain (P : Measure Data) (F : ℝ → ℝ) (φ ψ : Data → ℝ) (i : Alt) : ℝ :=
  Real.exp (-((i.a ^ 2 + i.b ^ 2) / 2)) * ∫ p, (ψ p - φ p) * K F i p ∂P

structure KernelConditions (P : Measure Data) (F : ℝ → ℝ) : Prop where
  measurable : Measurable F
  monotone : MonotoneOn F (Ici 0)
  shifted : ∀ i : Alt, Integrable (K F i) P
  central : ∀ i : Alt, Integrable (nullK F i ∘ coordQ) P

variable {P : Measure Data} {F : ℝ → ℝ}

theorem KernelConditions.integrable (h : KernelConditions P F) (i : Alt) :
    Integrable (Bdiff F i) P :=
  ((h.shifted i).sub (h.central i)).div_const (i.a ^ 2)

def KernelConditions.weights (h : KernelConditions P F) (i : Alt) : Lp ℝ 1 P :=
  (h.integrable i).toL1 (Bdiff F i)

private theorem kernel_scale [IsProbabilityMeasure P] {α : ℝ} {D : Set Data} (φ : Test Data)
    (hφ : φ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (h : KernelConditions P F) (ψ : Data → ℝ)
    (hψ : ψ ∈ calibratedTests P coordQ α D φ.reject) (i : Alt) :
    rescaledGain (kernelGain P F φ.reject) Alt.a Alt.b ψ i =
      ∫ p, (ψ p - φ.reject p) * (h.weights i) p ∂P := by
  let τ : Test Data := ⟨ψ, hψ.1, hψ.2.1⟩
  have hw : Measurable (nullK F i) := h.measurable.comp (measurable_const.mul measurable_id)
  refine (rescaling_identity P τ φ hψ hφ _ hw (h.central i) _ (h.shifted i)
    i.a i.b (kernelGain P F φ.reject ψ i) rfl).trans ?_
  apply integral_congr_ae
  filter_upwards [(h.integrable i).coeFn_toL1] with p hp
  exact congrArg (fun c => (ψ p - φ.reject p) * c) hp.symm

private theorem kernel_compare [IsProbabilityMeasure P] {α : ℝ} {D : Set Data}
    (φ ψ χ : Test Data)
    (hφ : φ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (hψ : ψ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (hχ : χ.reject ∈ calibratedTests P coordQ α D φ.reject)
    (h : KernelConditions P F) (i : Alt)
    (hle : (∫ p, ψ.reject p * Bdiff F i p ∂P) ≤ ∫ p, χ.reject p * Bdiff F i p ∂P) :
    kernelGain P F φ.reject ψ.reject i ≤ kernelGain P F φ.reject χ.reject i := by
  apply (mul_le_mul_iff_right₀ (div_pos (Real.exp_pos ((i.a ^ 2 + i.b ^ 2) / 2))
    (sq_pos_of_pos i.ha))).mp
  change rescaledGain (kernelGain P F φ.reject) Alt.a Alt.b ψ.reject i ≤
    rescaledGain (kernelGain P F φ.reject) Alt.a Alt.b χ.reject i
  rw [kernel_scale φ hφ h _ hψ, kernel_scale φ hφ h _ hχ]
  have he (τ : Test Data) : (∫ p, (τ.reject p - φ.reject p) * (h.weights i) p ∂P) =
      (∫ p, τ.reject p * Bdiff F i p ∂P) - ∫ p, φ.reject p * Bdiff F i p ∂P := by
    rw [← integral_sub (times_test P τ (h.integrable i)) (times_test P φ (h.integrable i))]
    apply integral_congr_ae
    filter_upwards [(h.integrable i).coeFn_toL1] with p hp
    rw [sub_mul, show (h.weights i) p = Bdiff F i p from hp]
  rw [he ψ, he χ]
  exact sub_le_sub hle le_rfl

/-- The exact positive-infimum hypothesis of `lem:positive` in statistic
space. This is a proposition. The definition does not assert it holds. -/
def PositiveDual (P : Measure Data) (φ : Test Data) (α ξ τ : ℝ) (h : KernelConditions P F) :
    Prop :=
  0 < ⨅ ρ : FinitePrior Alt,
    momentObjective P (calibratedTests P coordQ α (agreement ξ) φ.reject)
      φ.reject h.weights ρ /
    tiltNormalizer (fun i => Real.exp (τ * (i.a ^ 2 + i.b ^ 2) / 2)) ρ

private theorem randomized_kernel_floor [IsProbabilityMeasure P] {α ξ τ : ℝ}
    (hξ : 0 ≤ ξ) (φ : Test Data)
    (hφ : φ.reject ∈ calibratedTests P coordQ α (agreement ξ) φ.reject)
    (h : KernelConditions P F) (hp : PositiveDual P φ α ξ τ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ψ ∈ calibratedTests P coordQ α (agreement ξ) φ.reject,
      ∀ i : Alt, δ * i.a ^ 2 * Real.exp (-(1 - τ) * (i.a ^ 2 + i.b ^ 2) / 2) ≤
        kernelGain P F φ.reject ψ i :=
  calibrated_floor_of_positive_dual P coordQ α (agreement ξ) φ.reject
    coordQ_measurable (agreement_measurable hξ) hφ h.weights
    (kernelGain P F φ.reject) Alt.a Alt.b τ Alt.ha (kernel_scale φ hφ h) hp

private theorem kernel_purifiable {ξ : ℝ} (hξ : 0 ≤ ξ) (h : KernelConditions P F)
    (i : Alt) (y : ℝ × ℝ) (hy : ξ < y.1) :
    MonotoneOn (fun x => Bdiff F i (y, x)) (Ici (endpoint ξ y.1 y.2)) := by
  change MonotoneOn (likelihoodDiff F i.a i.b y.1 y.2) _
  exact likelihoodDiff_mono h.monotone i.a i.b y.2 (hξ.trans_lt hy)
    (endpoint_nonneg hξ hy y.2)

/-- `sec:dual`, `eq:floor`. Theorem 1's construction in statistic space
conditional on `lem:positive`, calibration and the likelihood inputs.
The test and δ are chosen before either component of the mean. -/
theorem binary_floor_of_positive_dual [NullSingletonClass μ]
    (ht : StrictAntiOn (tail μ) (Ici 0)) {α ξ τ : ℝ} (hξ : 0 ≤ ξ)
    (φ : Test Data) (hb : φ.Binary)
    (hφ : φ.reject ∈ calibratedTests (ν.prod μ) coordQ α (agreement ξ) φ.reject)
    (h : KernelConditions (ν.prod μ) F) (hp : PositiveDual (ν.prod μ) φ α ξ τ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ χ : Test Data, χ.Binary ∧
      χ.reject ∈ calibratedTests (ν.prod μ) coordQ α (agreement ξ) φ.reject ∧
      ∀ i : Alt, δ * i.a ^ 2 * Real.exp (-(1 - τ) * (i.a ^ 2 + i.b ^ 2) / 2) ≤
        kernelGain (ν.prod μ) F φ.reject χ.reject i := by
  obtain ⟨δ, hd, ψ, hψ, hg⟩ := randomized_kernel_floor (P := ν.prod μ)
    (F := F) (α := α) (τ := τ) hξ φ hφ h hp
  let σ : Test Data := ⟨ψ, hψ.1, hψ.2.1⟩
  have hσ : σ.reject ∈ calibratedTests (ν.prod μ) coordQ α (agreement ξ) φ.reject := hψ
  obtain ⟨χ, hc, hχ, hbetter⟩ := purify_calibrated ν μ ht (α := α) hξ (φ := φ) hb σ hσ
  refine ⟨δ, hd, χ, hc, hχ, fun i => ?_⟩
  have hcomp := kernel_compare (P := ν.prod μ) (F := F) (α := α) (D := agreement ξ)
    φ σ χ hφ hσ hχ h i (hbetter (Bdiff F i) (h.integrable i) (kernel_purifiable hξ h i))
  exact le_trans (hg i) hcomp

end CLRT
