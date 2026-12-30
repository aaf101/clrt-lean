module

public import CLRT.Decision
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.Rearrange

/-! Section `sec:dual`, proof of `thm:main` given `lem:positive`.
We work on the residual coordinate d, with fixed (q, |z|). The interval
where changes are allowed is (l, ∞). The upper-tail probability below is
1 − G(d). No likelihood weight enters the definition of the new test. -/

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def tail (x : ℝ) : ℝ := ∫ _ in Ioi x, (1 : ℝ) ∂μ

omit [IsProbabilityMeasure μ] in
theorem tail_eq (x : ℝ) : tail μ x = μ.real (Ioi x) := by
  simp [tail, integral_const]

private theorem threshold [NullSingletonClass μ] {l m : ℝ}
    (hpos : 0 < m) (hle : m ≤ tail μ l) : ∃ t ≥ l, tail μ t = m := by
  have hcont : ContinuousOn (tail μ) (Ici l) :=
    (integrable_const (1 : ℝ) (μ := μ)).integrableOn.continuousOn_Ici_primitive_Ioi
  have hlim : Tendsto (tail μ) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (μ := μ) (f := fun _ => (1 : ℝ)) tendsto_id
  obtain ⟨b, hbl, hbm⟩ := ((eventually_ge_atTop l).and (hlim.eventually (gt_mem_nhds hpos))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hbl (hcont.mono Icc_subset_Ici_self)
    (show m ∈ Icc (tail μ b) (tail μ l) from ⟨hbm.le, hle⟩)
  exact ⟨t, ht.1, he⟩

/-- The upper interval where changes are permitted, with the test made
zero outside it for the purpose of computing the probability to move. -/
def inside (l : ℝ) (ψ : Test ℝ) : Test ℝ where
  reject := (Ioi l).indicator ψ.reject
  measurable := ψ.measurable.indicator measurableSet_Ioi
  bounds x := by
    by_cases h : x ∈ Ioi l
    · simpa [h] using ψ.bounds x
    · simp [h]

def mass (l : ℝ) (ψ : Test ℝ) : ℝ := ∫ x, (inside l ψ).reject x ∂μ

omit [IsProbabilityMeasure μ] in
theorem mass_eq (l : ℝ) (ψ : Test ℝ) :
    mass μ l ψ = ∫ x in Ioi l, ψ.reject x ∂μ := integral_indicator measurableSet_Ioi

theorem mass_bounds (l : ℝ) (ψ : Test ℝ) : mass μ l ψ ∈ Icc 0 (tail μ l) := by
  refine ⟨integral_nonneg (fun x => ((inside l ψ).bounds x).1), ?_⟩
  rw [mass_eq]
  exact integral_mono (ψ.integrable _) (integrable_const _) (fun x => (ψ.bounds x).2)

omit [IsProbabilityMeasure μ] in
theorem tail_measurable [IsFiniteMeasure μ] :
    Measurable (tail μ) := by
  have ha : Antitone (tail μ) := by
    intro x y h
    rw [tail_eq, tail_eq]
    exact measureReal_mono (Ioi_subset_Ioi h)
  exact ha.measurable

/-- `sec:dual`. Inside I reject if G(d) > 1 − m. -/
def upper (l m : ℝ) : Test ℝ where
  reject := {x | l < x ∧ tail μ x < m}.indicator 1
  measurable := measurable_one.indicator
    (measurableSet_Ioi.inter (measurableSet_lt (tail_measurable μ) measurable_const))
  bounds x := by simp only [indicator, Pi.one_apply]; split <;> simp

private theorem upper_eq {l t : ℝ} (hlt : l ≤ t)
    (h : StrictAntiOn (tail μ) (Ici l)) :
    (upper μ l (tail μ t)).reject = (Ioi t).indicator 1 := by
  have e : {x | l < x ∧ tail μ x < tail μ t} = Ioi t := by
    ext x
    constructor
    · rintro ⟨hlx, hx⟩
      exact lt_of_not_ge fun hxt => hx.not_ge (h.antitoneOn hlx.le hlt hxt)
    · intro htx
      have hlx := lt_of_le_of_lt hlt (show t < x from htx)
      exact ⟨hlx, h hlt hlx.le htx⟩
  unfold upper
  simp only [e]

private theorem upper_zero (l : ℝ) : (upper μ l 0).reject = 0 := by
  funext x
  have h : ¬ tail μ x < 0 := by rw [tail_eq]; exact measureReal_nonneg.not_gt
  simp [upper, h, indicator]

/-- `sec:dual`. The probability moved inside I is exactly preserved,
including zero mass and full mass. -/
theorem upper_mass [NullSingletonClass μ] {l : ℝ} (h : StrictAntiOn (tail μ) (Ici l))
    (ψ : Test ℝ) :
    (∫ x, (upper μ l (mass μ l ψ)).reject x ∂μ) = mass μ l ψ := by
  obtain ⟨hn, hm⟩ := mass_bounds μ l ψ
  rcases hn.eq_or_lt with e|e
  · rw [← e, upper_zero]
    simp
  · obtain ⟨t, ht, he⟩ := threshold μ e hm
    rw [← he, upper_eq μ ht h, integral_indicator_one measurableSet_Ioi, tail_eq]

omit [IsProbabilityMeasure μ] in
private theorem weighted_integrable (ψ : Test ℝ) {B : ℝ → ℝ} (hB : Integrable B μ) :
    Integrable (fun x => ψ.reject x * B x) μ := by
  refine hB.bdd_mul (c := 1) ψ.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ψ.bounds x).1]
  exact (ψ.bounds x).2

private theorem centered (ψ : Test ℝ) {B : ℝ → ℝ} (hB : Integrable B μ) (c : ℝ) :
    (∫ x, ψ.reject x * (B x - c) ∂μ) =
      (∫ x, ψ.reject x * B x ∂μ) - (∫ x, ψ.reject x ∂μ) * c := by
  simp only [mul_sub]
  rw [integral_sub (weighted_integrable μ ψ hB) ((ψ.integrable μ).mul_const c),
    integral_mul_const]

private theorem threshold_sign {l t : ℝ} (ht : l ≤ t)
    (h : StrictAntiOn (tail μ) (Ici l)) (ψ : Test ℝ)
    {B : ℝ → ℝ} (hb : MonotoneOn B (Ici l)) (x : ℝ) :
    (inside l ψ).reject x * (B x - B t) ≤
      (upper μ l (tail μ t)).reject x * (B x - B t) := by
  rw [upper_eq μ ht h]
  change (Ioi l).indicator ψ.reject x * _ ≤ _
  by_cases hx : l < x
  · rw [indicator_of_mem (show x ∈ Ioi l from hx)]
    by_cases htx : t < x
    · rw [indicator_of_mem (show x ∈ Ioi t from htx)]
      exact mul_le_mul_of_nonneg_right (ψ.bounds x).2 (sub_nonneg.mpr (hb ht hx.le htx.le))
    · rw [indicator_of_notMem (show x ∉ Ioi t from htx), zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ψ.bounds x).1
        (sub_nonpos.mpr (hb hx.le ht (le_of_not_gt htx)))
  · have htx : ¬ t < x := fun h' => hx (lt_of_le_of_lt ht h')
    simp [hx, htx]

/-- `sec:dual`. One choice of rejection region improves the integral
against every integrable weight increasing on the permitted interval. -/
theorem upper_gain [NullSingletonClass μ] {l : ℝ} (h : StrictAntiOn (tail μ) (Ici l))
    (ψ : Test ℝ) {B : ℝ → ℝ} (hi : Integrable B μ) (hb : MonotoneOn B (Ici l)) :
    (∫ x, (inside l ψ).reject x * B x ∂μ) ≤
    ∫ x, (upper μ l (mass μ l ψ)).reject x * B x ∂μ := by
  obtain ⟨hn, hm⟩ := mass_bounds μ l ψ
  rcases hn.eq_or_lt with e|e
  · have hz : (inside l ψ).reject =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => ((inside l ψ).bounds x).1)
        ((inside l ψ).integrable μ)).mp e.symm
    rw [← e, upper_zero]
    apply le_of_eq
    exact integral_congr_ae (hz.mul (ae_eq_refl B))
  · obtain ⟨t, ht, he⟩ := threshold μ e hm
    have hc : Integrable (fun x => B x - B t) μ := hi.sub (integrable_const _)
    have hs := integral_mono (weighted_integrable μ (inside l ψ) hc)
      (weighted_integrable μ (upper μ l (tail μ t)) hc) (threshold_sign μ ht h ψ hb)
    rw [centered μ _ hi, centered μ _ hi, he, upper_mass μ h ψ] at hs
    exact (sub_le_sub_iff_right _).mp hs

/-- `sec:dual`. Retain the original test at every point outside I. -/
def purify (l : ℝ) (ψ : Test ℝ) : Test ℝ where
  reject x := if l < x then (upper μ l (mass μ l ψ)).reject x else ψ.reject x
  measurable := Measurable.ite measurableSet_Ioi (upper μ l (mass μ l ψ)).measurable ψ.measurable
  bounds x := by
    split
    · exact (upper μ l (mass μ l ψ)).bounds x
    · exact ψ.bounds x

theorem purify_agrees (l : ℝ) (ψ : Test ℝ) {x : ℝ} (hx : x ≤ l) :
    (purify μ l ψ).reject x = ψ.reject x := by
  simp [purify, hx.not_gt]

theorem purify_binary (l : ℝ) (ψ : Test ℝ)
    (h : ∀ x ≤ l, ψ.reject x = 0 ∨ ψ.reject x = 1) : (purify μ l ψ).Binary := by
  intro x
  by_cases hx : l < x
  · simpa [purify, hx, upper, indicator] using le_or_gt (mass μ l ψ) (tail μ x)
  · rw [purify_agrees μ l ψ (le_of_not_gt hx)]
    exact h x (le_of_not_gt hx)

private theorem purify_eq (l : ℝ) (ψ : Test ℝ) (x : ℝ) :
    (purify μ l ψ).reject x =
      ψ.reject x - (inside l ψ).reject x + (upper μ l (mass μ l ψ)).reject x := by
  by_cases hx : l < x <;> simp [purify, inside, upper, indicator, hx]

/-- `sec:dual`, `eq:size`. Purification preserves rejection probability
at each fixed (q, |z|). -/
theorem purify_mass [NullSingletonClass μ] {l : ℝ} (h : StrictAntiOn (tail μ) (Ici l))
    (ψ : Test ℝ) : (∫ x, (purify μ l ψ).reject x ∂μ) = ∫ x, ψ.reject x ∂μ := by
  simp only [purify_eq μ l ψ]
  have hi : Integrable (fun x => ψ.reject x - (inside l ψ).reject x) μ :=
    (ψ.integrable μ).sub ((inside l ψ).integrable μ)
  rw [integral_add hi ((upper μ l (mass μ l ψ)).integrable μ),
    integral_sub (ψ.integrable μ) ((inside l ψ).integrable μ), upper_mass μ h ψ]
  exact sub_add_cancel _ _

/-- `sec:dual`. Purification weakly increases the expected weighted rejection
probability, with the same test for every weight B. -/
theorem purify_gain [NullSingletonClass μ] {l : ℝ} (h : StrictAntiOn (tail μ) (Ici l))
    (ψ : Test ℝ) {B : ℝ → ℝ} (hi : Integrable B μ) (hb : MonotoneOn B (Ici l)) :
    (∫ x, ψ.reject x * B x ∂μ) ≤ ∫ x, (purify μ l ψ).reject x * B x ∂μ := by
  simp only [purify_eq μ l ψ, add_mul, sub_mul]
  have hj : Integrable (fun x => ψ.reject x * B x - (inside l ψ).reject x * B x) μ :=
    (weighted_integrable μ ψ hi).sub (weighted_integrable μ (inside l ψ) hi)
  rw [integral_add hj (weighted_integrable μ _ hi),
    integral_sub (weighted_integrable μ ψ hi) (weighted_integrable μ (inside l ψ) hi)]
  linarith only [upper_gain μ h ψ hi hb]

section Joint

variable {Y : Type*} [MeasurableSpace Y]

def sectionTest (ψ : Test (Y × ℝ)) (y : Y) : Test ℝ :=
  ⟨fun x => ψ.reject (y, x), ψ.measurable.comp (measurable_const.prodMk measurable_id),
    fun x => ψ.bounds (y, x)⟩

theorem measurable_mass {l : Y → ℝ} (hl : Measurable l) (ψ : Test (Y × ℝ)) :
    Measurable (fun y => mass μ (l y) (sectionTest ψ y)) := by
  have hm : MeasurableSet {p : Y × ℝ | l p.1 < p.2} :=
    measurableSet_lt (hl.comp measurable_fst) measurable_snd
  have hf := (ψ.measurable.indicator hm).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := μ)).measurable

/-- `sec:dual`. The threshold rule depends measurably on the conditioning
variables. The set A marks the sections where changing decisions is allowed. -/
def joint {A : Set Y} (hA : MeasurableSet A) {l : Y → ℝ} (hl : Measurable l)
    (ψ : Test (Y × ℝ)) : Test (Y × ℝ) := by
  classical
  refine ⟨fun p => if p.1 ∈ A then (purify μ (l p.1) (sectionTest ψ p.1)).reject p.2
    else ψ.reject p, ?_, ?_⟩
  · have ht : MeasurableSet {p : Y × ℝ | l p.1 < p.2} :=
      measurableSet_lt (hl.comp measurable_fst) measurable_snd
    have hm := measurableSet_lt ((tail_measurable μ).comp measurable_snd)
      ((measurable_mass μ hl ψ).comp measurable_fst)
    exact Measurable.ite (measurable_fst hA)
      (Measurable.ite ht (measurable_one.indicator (ht.inter hm)) ψ.measurable) ψ.measurable
  · intro p
    split
    · exact (purify μ _ (sectionTest ψ _)).bounds _
    · exact ψ.bounds _

variable {A : Set Y} (hA : MeasurableSet A) {l : Y → ℝ} (hl : Measurable l)
  (ψ : Test (Y × ℝ))

theorem joint_agrees {y : Y} {x : ℝ} (h : ¬ (y ∈ A ∧ l y < x)) :
    (joint μ hA hl ψ).reject (y, x) = ψ.reject (y, x) := by
  by_cases hy : y ∈ A
  · have hx : x ≤ l y := le_of_not_gt fun he => h ⟨hy, he⟩
    simp [joint, hy, purify_agrees μ _ _ hx, sectionTest]
  · simp [joint, hy]

theorem joint_binary (h : ∀ y x, ¬ (y ∈ A ∧ l y < x) →
    ψ.reject (y, x) = 0 ∨ ψ.reject (y, x) = 1) : (joint μ hA hl ψ).Binary := by
  rintro ⟨y, x⟩
  by_cases hy : y ∈ A
  · simp only [joint, hy, ↓reduceIte]
    exact purify_binary μ _ _ (fun d hd => h y d (fun hn => hd.not_gt hn.2)) x
  · have h' : ¬ (y ∈ A ∧ l y < x) := fun hn => hy hn.1
    rw [joint_agrees μ hA hl ψ h']
    exact h y x h'

theorem joint_size [NullSingletonClass μ] (h : ∀ y ∈ A, StrictAntiOn (tail μ) (Ici (l y)))
    (y : Y) : (∫ x, (joint μ hA hl ψ).reject (y, x) ∂μ) = ∫ x, ψ.reject (y, x) ∂μ := by
  by_cases hy : y ∈ A
  · simp only [joint, hy, ↓reduceIte]
    exact purify_mass μ (h y hy) (sectionTest ψ y)
  · simp [joint, hy]

/-- `sec:dual`. Fubini lifts all the conditional comparisons simultaneously
to unconditional comparisons under a common product reference law. -/
theorem joint_gain [NullSingletonClass μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (h : ∀ y ∈ A, StrictAntiOn (tail μ) (Ici (l y)))
    {B : Y × ℝ → ℝ} (hi : Integrable B (ν.prod μ))
    (hb : ∀ y ∈ A, MonotoneOn (fun x => B (y, x)) (Ici (l y))) :
    (∫ p, ψ.reject p * B p ∂ν.prod μ) ≤ ∫ p, (joint μ hA hl ψ).reject p * B p ∂ν.prod μ := by
  have hint (τ : Test (Y × ℝ)) : Integrable (fun p => τ.reject p * B p) (ν.prod μ) := by
    refine hi.bdd_mul (c := 1) τ.measurable.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (τ.bounds p).1]
    exact (τ.bounds p).2
  rw [integral_prod _ (hint ψ), integral_prod _ (hint (joint μ hA hl ψ))]
  apply integral_mono_ae (hint ψ).integral_prod_left (hint (joint μ hA hl ψ)).integral_prod_left
  filter_upwards [hi.prod_right_ae] with y hy
  by_cases ha : y ∈ A
  · simp only [joint, ha, ↓reduceIte]
    exact purify_gain μ (h y ha) (sectionTest ψ y) hy (hb y ha)
  · simp [joint, ha]

end Joint
end CLRT.Rearrange
