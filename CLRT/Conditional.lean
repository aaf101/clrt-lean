module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conditional admissibility

For `prop:conditional`, write the quadratic form in coordinates with the
first axis parallel to t. A local improvement along every axis would
force each second moment of the rejection measure to increase. The
threshold rule precludes such an increase. Differentiating the two
moment generating functions at zero implements the second-order
comparison without a separate Taylor remainder estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CLRT.Conditional

private theorem second_nonneg {g : ℝ → ℝ} (hc : ContinuousAt g 0)
    (hmin : IsLocalMin g 0) : 0 ≤ iteratedDeriv 2 g 0 := by
  by_contra! hneg
  have hd : deriv (deriv g) 0 < 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hd hmin.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] (fun _ => g 0) := by
    filter_upwards [hmin, hmax] with s hl hu
    exact le_antisymm hu hl
  have hn := he.deriv.deriv_eq
  simp only [deriv_const'] at hn
  exact hd.ne hn

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A possibly randomized test for the fixed-t problem of `prop:conditional`. -/
def Valid (f : Ω → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1

private def rejected (μ : Measure Ω) (f : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

private theorem rejected_le (μ : Measure Ω) {f : Ω → ℝ} (hf : Valid f) :
    rejected μ f ≤ μ := by
  calc
    rejected μ f ≤ μ.withDensity 1 :=
      withDensity_mono (ae_of_all _ (fun x => ENNReal.ofReal_le_one.mpr (hf.2 x).2))
    _ = μ := withDensity_one

private theorem rejected_integral (μ : Measure Ω) {f : Ω → ℝ} (hf : Valid f)
    (g : Ω → ℝ) : (∫ x, g x ∂rejected μ f) = ∫ x, f x * g x ∂μ := by
  rw [rejected, integral_withDensity_eq_integral_toReal_smul hf.1.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [ENNReal.toReal_ofReal (hf.2 x).1, smul_eq_mul])

private theorem interior_zero {μ : Measure Ω} {X : Ω → ℝ}
    (hx : ∀ s : ℝ, Integrable (fun x => Real.exp (s * X x)) μ)
    {f : Ω → ℝ} (hf : Valid f) :
    0 ∈ interior (integrableExpSet X (rejected μ f)) := by
  have hset : integrableExpSet X (rejected μ f) = univ :=
    eq_univ_of_forall fun s => (hx s).mono_measure (rejected_le μ hf)
  rw [hset, interior_univ]
  exact mem_univ _

/-- Axial power via the likelihood ratio in `eq:experiment`, at a
shift s along a standardized coordinate X. -/
def axialPower (μ : Measure Ω) (X f : Ω → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2) / 2) * ∫ x, f x * Real.exp (s * X x) ∂μ

private theorem mgf_rejected (μ : Measure Ω) (X : Ω → ℝ) {f : Ω → ℝ} (hf : Valid f)
    (s : ℝ) : mgf X (rejected μ f) s = ∫ x, f x * Real.exp (s * X x) ∂μ :=
  rejected_integral μ hf _

private theorem local_moments {μ : Measure Ω} {X ψ φ : Ω → ℝ} (hψ : Valid ψ) (hφ : Valid φ)
    (hx : ∀ s : ℝ, Integrable (fun x => Real.exp (s * X x)) μ)
    (hs : (∫ x, ψ x ∂μ) ≤ ∫ x, φ x ∂μ)
    (hp : ∀ᶠ s in 𝓝[≠] (0 : ℝ), axialPower μ X φ s ≤ axialPower μ X ψ s) :
    (∫ x, ψ x ∂μ) = (∫ x, φ x ∂μ) ∧
    (∫ x, φ x * X x ^ 2 ∂μ) ≤ ∫ x, ψ x * X x ^ 2 ∂μ := by
  let g := mgf X (rejected μ ψ) - mgf X (rejected μ φ)
  have h₁ := interior_zero hx hψ
  have h₂ := interior_zero hx hφ
  have hg : ContinuousAt g 0 :=
    (analyticAt_mgf h₁).continuousAt.sub (analyticAt_mgf h₂).continuousAt
  have he : g 0 = (∫ x, ψ x ∂μ) - ∫ x, φ x ∂μ := by
    simp [g, mgf_rejected μ X hψ, mgf_rejected μ X hφ]
  have hnn : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 ≤ g s := by
    filter_upwards [hp] with s h
    change 0 ≤ mgf X (rejected μ ψ) s - mgf X (rejected μ φ) s
    rw [sub_nonneg, mgf_rejected μ X hψ, mgf_rejected μ X hφ]
    exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h
  have hz : g 0 = 0 := le_antisymm (he.trans_le (sub_nonpos.mpr hs))
    (ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hg) hnn)
  refine ⟨sub_eq_zero.mp (he.symm.trans hz), ?_⟩
  have hl : IsLocalMin g 0 := by
    change ∀ᶠ s in 𝓝 (0 : ℝ), g 0 ≤ g s
    rw [← nhdsNE_sup_pure (0 : ℝ), eventually_sup]
    exact ⟨by rwa [hz], by simp⟩
  have h := second_nonneg hg hl
  unfold g at h
  rw [iteratedDeriv_sub (analyticAt_mgf h₁).contDiffAt (analyticAt_mgf h₂).contDiffAt,
    iteratedDeriv_mgf_zero h₁, iteratedDeriv_mgf_zero h₂,
    rejected_integral μ hψ, rejected_integral μ hφ, sub_nonneg] at h
  exact h

private theorem weighted_integrable {μ : Measure Ω} {g f : Ω → ℝ}
    (hg : Integrable g μ) (hf : Valid f) : Integrable (fun x => f x * g x) μ := by
  apply hg.mono (hf.1.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf.2 x).2

variable [Fintype ι]

/-- Diagonal expression for S' Cₜ S from `prop:conditional`. -/
def quadratic (w : ι → ℝ) (X : ι → Ω → ℝ) (x : Ω) : ℝ := ∑ i, w i * (X i x) ^ 2

/-- Rejection at the quadratic boundary in `prop:conditional`. -/
def rule (w : ι → ℝ) (X : ι → Ω → ℝ) (c : ℝ) (x : Ω) : ℝ :=
  if c < quadratic w X x then 1 else 0

private theorem valid_rule (w : ι → ℝ) {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (c : ℝ) : Valid (rule w X c) := by
  have hq : Measurable (quadratic w X) := by
    unfold quadratic
    fun_prop
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hq)
    measurable_const measurable_const, ?_⟩
  intro x
  unfold rule
  split <;> simp

private def contrast (w : ι → ℝ) (X : ι → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i, w i * (f x * (X i x) ^ 2)) - c * f x

omit [MeasurableSpace Ω] in
private theorem contrast_eq (w : ι → ℝ) (X : ι → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) (x : Ω) :
    contrast w X c f x = f x * (quadratic w X x - c) := by
  unfold contrast quadratic
  rw [mul_sub, Finset.mul_sum, mul_comm c]
  simp only [mul_left_comm (f x)]

private theorem contrast_integral {μ : Measure Ω} [IsFiniteMeasure μ] (w : ι → ℝ)
    {X : ι → Ω → ℝ} (hi : ∀ i, Integrable (fun x => X i x ^ 2) μ)
    (c : ℝ) {f : Ω → ℝ} (hf : Valid f) :
    Integrable (contrast w X c f) μ ∧
    (∫ x, contrast w X c f x ∂μ) =
      (∑ i, w i * ∫ x, f x * X i x ^ 2 ∂μ) - c * ∫ x, f x ∂μ := by
  have hw (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => w i * (f x * X i x ^ 2)) μ :=
    (weighted_integrable (hi i) hf).const_mul _
  have hs := integrable_finsetSum Finset.univ hw
  have hfi : Integrable f μ := by
    simpa only [mul_one] using weighted_integrable (integrable_const (1 : ℝ) (μ := μ)) hf
  refine ⟨hs.sub (hfi.const_mul c), ?_⟩
  unfold contrast
  rw [integral_sub hs (hfi.const_mul c), integral_finsetSum Finset.univ hw, integral_const_mul]
  simp only [integral_const_mul]

private theorem optimal_contrast {μ : Measure Ω}
    {w : ι → ℝ} {X : ι → Ω → ℝ} {c : ℝ} {ψ : Ω → ℝ}
    (hψ : Valid ψ) (hb : ∀ᵐ x ∂μ, quadratic w X x ≠ c)
    (hi : Integrable (contrast w X c (rule w X c)) μ)
    (hj : Integrable (contrast w X c ψ) μ)
    (h : (∫ x, contrast w X c (rule w X c) x ∂μ) ≤ ∫ x, contrast w X c ψ x ∂μ) :
    ψ =ᵐ[μ] rule w X c := by
  let φ := rule w X c
  have he (x : Ω) : contrast w X c φ x - contrast w X c ψ x =
      (φ x - ψ x) * (quadratic w X x - c) := by rw [contrast_eq, contrast_eq, sub_mul]
  have hn : 0 ≤ fun x => contrast w X c φ x - contrast w X c ψ x := by
    intro x
    change 0 ≤ contrast w X c φ x - contrast w X c ψ x
    rw [he]
    unfold φ rule
    split
    next hx => exact mul_nonneg (sub_nonneg.mpr (hψ.2 x).2) (sub_nonneg.mpr hx.le)
    next hx =>
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ.2 x).1)
        (sub_nonpos.mpr (le_of_not_gt hx))
  have hzero : (∫ x, contrast w X c φ x - contrast w X c ψ x ∂μ) = 0 :=
    le_antisymm (by rw [integral_sub hi hj]; exact sub_nonpos.mpr h) (integral_nonneg hn)
  have heq := (integral_eq_zero_iff_of_nonneg hn (hi.sub hj)).mp hzero
  filter_upwards [heq, hb] with x hx hxb
  change contrast w X c φ x - contrast w X c ψ x = 0 at hx
  rw [he] at hx
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hxb))).symm

/-- The moment comparison in `prop:conditional`. Under a finite null law
with exponential moments and a null boundary of measure zero, weak
improvement on arbitrarily short intervals along each score axis forces
agreement almost everywhere. The size restriction need only be weak. -/
theorem local_agreement [Nonempty ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w : ι → ℝ} {X : ι → Ω → ℝ} {c : ℝ} {ψ : Ω → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, Measurable (X i))
    (hx : ∀ i (s : ℝ), Integrable (fun x => Real.exp (s * X i x)) μ)
    (hb : ∀ᵐ x ∂μ, quadratic w X x ≠ c) (hψ : Valid ψ)
    (hs : (∫ x, ψ x ∂μ) ≤ ∫ x, rule w X c x ∂μ)
    (hp : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      axialPower μ (X i) (rule w X c) s ≤ axialPower μ (X i) ψ s) :
    ψ =ᵐ[μ] rule w X c := by
  have hφ := valid_rule w hm c
  have he (i : ι) := local_moments hψ hφ (hx i) hs (hp i)
  have hi (i : ι) : Integrable (fun x => X i x ^ 2) μ := by
    have hu : integrableExpSet (X i) μ = univ := eq_univ_of_forall (hx i)
    have h₀ : 0 ∈ interior (integrableExpSet (X i) μ) := by simp [hu]
    exact integrable_pow_of_mem_interior_integrableExpSet h₀ 2
  obtain ⟨h₁, e₁⟩ := contrast_integral w hi c hφ
  obtain ⟨h₂, e₂⟩ := contrast_integral w hi c hψ
  apply optimal_contrast hψ hb h₁ h₂
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [e₁, e₂, (he j).1]
  exact sub_le_sub (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (he i).2 (hw i))) le_rfl

section Gaussian

/-- Product Gaussian law of S in the rotated coordinates of `prop:conditional`. -/
def gaussian {k : ℕ} (m : Fin k → ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi fun i => gaussianReal (m i) 1

instance {k : ℕ} (m : Fin k → ℝ) : IsProbabilityMeasure (gaussian m) := by
  unfold gaussian
  infer_instance

private theorem ae_gaussian_sq_ne (r : ℝ) :
    ∀ᵐ x ∂gaussianReal 0 1, x ^ 2 ≠ r := by
  by_cases h : ∃ y : ℝ, y ^ 2 = r
  · obtain ⟨y, rfl⟩ := h
    have hne (s : ℝ) : ∀ᵐ x ∂gaussianReal 0 1, x ≠ s := by
      have : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      rw [ae_iff]
      simp only [not_ne_iff]
      exact measure_singleton s
    filter_upwards [hne y, hne (-y)] with x hx hy
    exact fun hxy => (sq_eq_sq_iff_eq_or_eq_neg.mp hxy).elim hx hy
  exact ae_of_all _ (fun x hx => h ⟨x, hx⟩)

variable {n : ℕ}

private theorem ae_sum_ne (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) (c : ℝ) :
    ∀ᵐ p ∂(gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ)), p.1 ^ 2 + g p.2 ≠ c := by
  have h : ∀ᵐ p ∂(gaussian (0 : Fin n → ℝ)).prod (gaussianReal 0 1),
      p.2 ^ 2 + g p.1 ≠ c := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · apply ae_of_all
      intro y
      filter_upwards [ae_gaussian_sq_ne (c - g y)] with x hx
      exact fun he => hx (eq_sub_of_add_eq he)
    · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

/-- The boundary has null probability in `prop:conditional`. The
coordinate along t has coefficient one. -/
theorem boundary_null (w : Fin (n + 1) → ℝ) (hw : w 0 = 1) (c : ℝ) :
    ∀ᵐ x ∂gaussian (0 : Fin (n + 1) → ℝ), quadratic w Function.eval x ≠ c := by
  let g (y : Fin n → ℝ) := ∑ j, w ((0 : Fin (n + 1)).succAbove j) * y j ^ 2
  have hg : Measurable g := by unfold g; fun_prop
  have hi := measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n + 1) => ℝ) (fun _ => gaussianReal 0 1) 0
  filter_upwards [hi.quasiMeasurePreserving.ae (ae_sum_ne g hg c)] with x hx
  unfold quadratic
  rw [Fin.sum_univ_succAbove _ 0, hw, one_mul]
  exact hx

private def weight (s x : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(s ^ 2) / 2) * Real.exp (s * x))

private theorem measurable_weight (s : ℝ) : Measurable (weight s) := by
  unfold weight
  fun_prop

private theorem gaussian_tilt (s : ℝ) :
    gaussianReal s 1 = (gaussianReal 0 1).withDensity (weight s) := by
  rw [gaussianReal_of_var_ne_zero s one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_weight s)]
  congr 1
  funext x
  have h : gaussianPDFReal s 1 x =
      gaussianPDFReal 0 1 x * (Real.exp (-(s ^ 2) / 2) * Real.exp (s * x)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [Pi.mul_apply, gaussianPDF, h, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

private theorem tilted_product (s : ℝ) (f : ℝ × (Fin n → ℝ) → ℝ) :
    (∫ x, f x ∂(gaussianReal s 1).prod (gaussian (0 : Fin n → ℝ))) =
    Real.exp (-(s ^ 2) / 2) *
      ∫ x, f x * Real.exp (s * x.1) ∂(gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ)) := by
  rw [gaussian_tilt s, prod_withDensity_left (measurable_weight s),
    integral_withDensity_eq_integral_toReal_smul
      (f := fun z : ℝ × (Fin n → ℝ) => weight s z.1) ((measurable_weight s).comp measurable_fst)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only [weight, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  ring

private theorem split_axis (i : Fin (n + 1)) (s : ℝ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
      (gaussian (Pi.single i s)) ((gaussianReal s 1).prod (gaussian (0 : Fin n → ℝ))) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
    (fun j => gaussianReal ((Pi.single i s : Fin (n + 1) → ℝ) j) 1) i
  simpa [gaussian, Pi.single_apply, Fin.succAbove_ne] using h

/-- The exponential integral used for the local argument in
`prop:conditional` equals power under a product of shifted Gaussian laws. -/
theorem gaussian_axis (i : Fin (n + 1)) (s : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    (∫ x, f x ∂gaussian (Pi.single i s)) =
      axialPower (gaussian 0) (Function.eval i) f s := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hi := MeasurePreserving.symm e (split_axis i s)
  have h₀ := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
    (fun _ => gaussianReal 0 1) i
  have hc : MeasurePreserving e (gaussian 0)
      ((gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ))) := h₀
  rw [← hi.integral_comp' f, tilted_product s (fun x => f (e.symm x))]
  rw [← hc.integral_comp' (fun x => f (e.symm x) * Real.exp (s * x.1))]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

/-- All Gaussian mean vectors in `eq:experiment` have the same null
sets. This handles both the S and T laws used in `prop:conditional`. -/
theorem gaussian_ac (a b : Fin n → ℝ) : gaussian a ≪ gaussian b := by
  induction n with
  | zero =>
    have h : a = b := Subsingleton.elim _ _
    subst a
    exact Measure.AbsolutelyContinuous.refl _
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let rest (m : Fin (n + 1) → ℝ) (j : Fin n) := m ((0 : Fin (n + 1)).succAbove j)
    have h (m : Fin (n + 1) → ℝ) :
        MeasurePreserving e (gaussian m) ((gaussianReal (m 0) 1).prod (gaussian (rest m))) :=
      measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun i => gaussianReal (m i) 1) 0
    have hi := (gaussianReal_absolutelyContinuous (a 0) one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' (b 0) one_ne_zero)
    have hc := (hi.prod (ih (rest a) (rest b))).map e.symm.measurable
    rw [(MeasurePreserving.symm e (h a)).map_eq, (MeasurePreserving.symm e (h b)).map_eq] at hc
    exact hc

/-- Positive loss at an arbitrarily weak nonzero shift in
`prop:conditional`, for a diagonal quadratic test. The Gaussian comparison
uses only signed shifts along the coordinate axes. -/
theorem gaussian_local_loss (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) (h₀ : w 0 = 1)
    (c : ℝ) {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : Valid ψ)
    (hs : (∫ x, ψ x ∂gaussian 0) ≤ ∫ x, rule w Function.eval c x ∂gaussian 0)
    (hd : ¬ ψ =ᵐ[gaussian 0] rule w Function.eval c) {η : ℝ} (hη : 0 < η) :
    ∃ (i : Fin (n + 1)) (s : ℝ), s ≠ 0 ∧ |s| < η ∧
      (∫ x, ψ x ∂gaussian (Pi.single i s)) <
        ∫ x, rule w Function.eval c x ∂gaussian (Pi.single i s) := by
  by_contra! hc
  apply hd
  refine local_agreement hw (fun i => measurable_pi_apply i) ?_
    (boundary_null w h₀ c) hψ hs ?_
  · intro i s
    exact (measurePreserving_eval (α := fun _ : Fin (n + 1) => ℝ)
      (fun _ => gaussianReal 0 1) i).integrable_comp_of_integrable
        (integrable_exp_mul_gaussianReal s)
  · intro i
    rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨η, hη, ?_⟩
    intro s hs₁ hs₂
    rw [Real.dist_eq, sub_zero] at hs₁
    rw [← gaussian_axis, ← gaussian_axis]
    exact hc i s hs₂ hs₁

/-- First assertion of `prop:conditional` in an orthonormal frame with
the first axis parallel to t. The perpendicular weight is c/(q+c).
Every weak improvement has identical power at every mean. -/
theorem admissible (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    {ψ : (Fin (n + 1) → ℝ) → ℝ} (hψ : Valid ψ) :
    let w : Fin (n + 1) → ℝ := fun i => if i = 0 then 1 else c / (q + c)
    let φ := rule w Function.eval c
    (∫ x, ψ x ∂gaussian 0) ≤ (∫ x, φ x ∂gaussian 0) →
    (∀ m, m ≠ 0 → (∫ x, φ x ∂gaussian m) ≤ ∫ x, ψ x ∂gaussian m) →
    ∀ m, (∫ x, ψ x ∂gaussian m) = ∫ x, φ x ∂gaussian m := by
  intro w φ hs hp m
  suffices he : ψ =ᵐ[gaussian 0] φ from integral_congr_ae ((gaussian_ac m 0).ae_le he)
  by_contra hd
  have hw (i) : 0 ≤ w i := by
    unfold w
    split
    · exact zero_le_one
    · exact (div_pos hc (add_pos hq hc)).le
  obtain ⟨i, s, hn, _, hl⟩ := gaussian_local_loss w hw (by simp [w]) c hψ hs hd
    (show (0 : ℝ) < 1 from zero_lt_one)
  have hm : (Pi.single i s : Fin (n + 1) → ℝ) ≠ 0 := by
    intro h
    apply hn
    simpa using congrFun h i
  exact hl.not_ge (hp _ hm)

end Gaussian

section Selection

open TopologicalSpace

/-- Countable selection in `prop:conditional`. If a loss occurs for
some parameter on a set of positive reference measure, a single
parameter has a measurable loss set of positive probability under its
own marginal law. Here the parameter space can itself be the punctured
ball of admissible first stages. -/
theorem common_loss {P : Type*} [TopologicalSpace P] [SeparableSpace P]
    {μ : Measure Ω} (ν : P → Measure Ω) (hac : ∀ p, μ ≪ ν p)
    (g : Ω → P → ℝ) (hc : ∀ x, Continuous (g x))
    (hm : ∀ p, Measurable fun x => g x p)
    (hl : ¬ ∀ᵐ x ∂μ, ∀ p, 0 ≤ g x p) :
    ∃ p, MeasurableSet {x | g x p < 0} ∧ 0 < ν p {x | g x p < 0} := by
  have : Nonempty P := by
    by_contra he
    exact hl (ae_of_all _ (fun _ p => (he ⟨p⟩).elim))
  by_contra h
  have hn (p : P) : ν p {x | g x p < 0} = 0 := by
    exact le_antisymm (le_of_not_gt (fun hp => h ⟨p, measurableSet_lt (hm p) measurable_const, hp⟩)) bot_le
  have hseq : ∀ᵐ x ∂μ, ∀ j : ℕ, 0 ≤ g x (denseSeq P j) := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    simp only [not_le]
    exact hac _ (hn (denseSeq P j))
  apply hl
  filter_upwards [hseq] with x hx
  intro p
  by_contra! hp
  obtain ⟨j, hj⟩ := (denseRange_denseSeq P).exists_mem_open
    (isOpen_lt (hc x) (continuous_const (y := (0 : ℝ)))) ⟨p, hp⟩
  exact (hx j).not_gt hj

end Selection

/-- The positive-probability conclusion of `prop:conditional` in rotated
coordinates, given conditional size, disagreement, continuity and
measurability of the gain, and access to small signed axial shifts.
The index P represents the first stages with 0 < rπ < η. The functions
a and b give the S and T means, with a expressed in the frame at t. -/
theorem gaussian_common_loss {n : ℕ} {P : Type*} [TopologicalSpace P]
    [TopologicalSpace.SeparableSpace P]
    (a : (Fin (n + 1) → ℝ) → P → (Fin (n + 1) → ℝ))
    (b : P → (Fin (n + 1) → ℝ))
    (w : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (c : (Fin (n + 1) → ℝ) → ℝ)
    (ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ) :
    let φ := fun t => rule (w t) Function.eval (c t)
    let μ := gaussian (0 : Fin (n + 1) → ℝ)
    let g := fun t p => (∫ x, ψ t x ∂gaussian (a t p)) - ∫ x, φ t x ∂gaussian (a t p)
    (∀ᵐ t ∂μ, (∀ i, 0 ≤ w t i) ∧ w t 0 = 1 ∧ Valid (ψ t) ∧
      (∫ x, ψ t x ∂μ) ≤ (∫ x, φ t x ∂μ)) →
    (¬ ∀ᵐ t ∂μ, ψ t =ᵐ[μ] φ t) →
    (∀ t, ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin (n + 1)) (s : ℝ), s ≠ 0 → |s| < ε →
      ∃ p, a t p = Pi.single i s) →
    (∀ t, Continuous (g t)) → (∀ p, Measurable fun t => g t p) →
    ∃ p, MeasurableSet {t | g t p < 0} ∧ 0 < gaussian (b p) {t | g t p < 0} := by
  intro φ μ g hs hd hax hc hm
  apply common_loss (fun p => gaussian (b p)) (fun p => gaussian_ac 0 (b p)) g hc hm
  intro h
  apply hd
  filter_upwards [hs, h] with t ht hnp
  by_contra hne
  obtain ⟨ε, hε, hsh⟩ := hax t
  obtain ⟨hw, h₀, hv, hsize⟩ := ht
  obtain ⟨i, s, hn, hsmall, hl⟩ :=
    gaussian_local_loss (w t) hw h₀ (c t) hv hsize hne hε
  obtain ⟨p, he⟩ := hsh i s hn hsmall
  have hgain := sub_nonneg.mp (hnp p)
  rw [he] at hgain
  exact hl.not_ge hgain

end CLRT.Conditional
end
