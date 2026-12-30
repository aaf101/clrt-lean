module

public import CLRT.Rotation
public import CLRT.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The independent projection and residual under the central Gaussian law

Section `sec:clrt` and Appendix `sec:calproof`. The chi-square measure is
defined by its Gaussian sum of squares. Rotations are chosen for a fixed t,
so no measurable selection of a frame depending on t is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT
open Conditional (gaussian)

variable {n : ℕ}

/-- Section `sec:clrt`. The law χ²ₙ, defined using n independent standard normals. -/
def chiSqLaw (n : ℕ) : Measure ℝ := (gaussian (0 : Fin n → ℝ)).map colSq

private theorem colSq_measurable : Measurable (colSq (ι := Fin n)) := by
  unfold colSq
  fun_prop

instance (n : ℕ) : IsProbabilityMeasure (chiSqLaw n) :=
  (Measure.isProbabilityMeasure_map_iff colSq_measurable.aemeasurable).mpr inferInstance

private theorem ae_colSq_ne (c : ℝ) :
    ∀ᵐ s ∂gaussian (0 : Fin (n+1) → ℝ), colSq s ≠ c := by
  simpa [Conditional.quadratic, colSq, Function.eval] using
    (Conditional.boundary_null (fun _ : Fin (n+1) => 1) rfl c)

/-- Appendix `sec:calproof`. A chi-square variate with positive degrees
of freedom has no atoms, including at zero. -/
instance (n : ℕ) : NullSingletonClass (chiSqLaw (n+1)) := by
  constructor
  intro c
  unfold chiSqLaw
  rw [Measure.map_apply colSq_measurable (measurableSet_singleton c)]
  have h := ae_colSq_ne (n := n) c
  rw [ae_iff] at h
  simpa only [not_ne_iff, Set.preimage, Set.mem_singleton_iff] using h

private theorem gaussian_open_pos (k : ℕ) :
    (gaussian (0 : Fin k → ℝ)).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro U ho hn
    exact ((gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
      (ho.measure_pos volume hn)).ne'
  change (Measure.pi fun _ : Fin k => gaussianReal 0 1).IsOpenPosMeasure
  infer_instance

/-- Appendix `sec:calproof`. Every nonempty open positive interval receives
positive chi-square mass, by full support of the independent coordinates. -/
theorem chiSqLaw_interval (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < chiSqLaw (n+1) (Ioo a b) := by
  have : (gaussian (0 : Fin (n+1) → ℝ)).IsOpenPosMeasure := gaussian_open_pos _
  have hc : Continuous (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  unfold chiSqLaw
  rw [Measure.map_apply colSq_measurable measurableSet_Ioo]
  apply (isOpen_Ioo.preimage hc).measure_pos (gaussian (0 : Fin (n+1) → ℝ))
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  refine ⟨aligned 0 x, ?_⟩
  have h : colSq (aligned (0 : Fin (n+1)) x) = x := by
    simpa [colSq, aligned, ite_pow] using Real.sq_sqrt (ha.trans hx.le)
  exact show colSq (aligned (0 : Fin (n+1)) x) ∈ Ioo a b by rw [h]; exact ⟨hx, hx'⟩

/-- Section `sec:dual`. The tail used to purify the test is strictly
decreasing on the full nonnegative residual axis. -/
theorem chiSqLaw_tail_strict (n : ℕ) :
    StrictAntiOn (Rearrange.tail (chiSqLaw (n+1))) (Ici 0) := by
  intro a ha b _ hab
  rw [Rearrange.tail_eq, Rearrange.tail_eq, ← sub_pos,
    ← measureReal_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi, Ioi_sdiff_Ioi]
  have h : 0 < chiSqLaw (n+1) (Ioc a b) :=
    (chiSqLaw_interval n ha hab).trans_le (measure_mono Ioo_subset_Ioc_self)
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- Section `sec:clrt`. The squared norm is nonnegative almost surely. -/
theorem chiSqLaw_nonneg (n : ℕ) : ∀ᵐ x ∂chiSqLaw n, 0 ≤ x := by
  unfold chiSqLaw
  rw [ae_map_iff colSq_measurable.aemeasurable measurableSet_Ici]
  exact ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Appendix `sec:calproof`. The marginal CDF is one minus the strict tail. -/
theorem chiSqLaw_cdf_alias (x : ℝ) :
    (chiSqLaw 1).real (Iic x) = 1 - Rearrange.tail (chiSqLaw 1) x := by
  rw [Rearrange.tail_eq, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

/-- Appendix `sec:calproof`. At nonpositive arguments the first CDF is zero. -/
theorem chiSqLaw_cdf_zero {x : ℝ} (hx : x ≤ 0) : (chiSqLaw 1).real (Iic x) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  have hn : ∀ᵐ y ∂chiSqLaw 1, y ≠ 0 := by rw [ae_iff]; simp
  have hp : ∀ᵐ y ∂chiSqLaw 1, x < y :=
    ((chiSqLaw_nonneg 1).and hn).mono fun _ h => hx.trans_lt (h.1.lt_of_ne h.2.symm)
  rw [ae_iff] at hp
  simpa only [not_lt, Iic] using hp

/-- Appendix `sec:calproof`. The actual χ²₁ and χ²ₙ₊₁ laws satisfy all the
regularity conditions for the calibration theorems in dimension n + 2. -/
def chiCalibration (n : ℕ) : Calibration.Law (chiSqLaw (n+1)) where
  F x := (chiSqLaw 1).real (Iic x)
  continuous := by
    have htail : Continuous (Rearrange.tail (chiSqLaw 1)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h : ContinuousOn (Rearrange.tail (chiSqLaw 1)) (Ici (x-1)) :=
        (integrable_const (1:ℝ) (μ := chiSqLaw 1)).integrableOn.continuousOn_Ici_primitive_Ioi
      exact h.continuousAt (Ici_mem_nhds (by linarith))
    simp_rw [chiSqLaw_cdf_alias]
    exact continuous_const.sub htail
  zero := chiSqLaw_cdf_zero
  strict := by
    intro x hx y hy hxy
    simp only [chiSqLaw_cdf_alias]
    exact sub_lt_sub_left (chiSqLaw_tail_strict 0 hx hy hxy) 1
  tail := by
    have ht : Tendsto (Rearrange.tail (chiSqLaw 1)) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero (μ := chiSqLaw 1) (f := fun _ => (1 : ℝ)) tendsto_id
    simp_rw [chiSqLaw_cdf_alias]
    simpa using ht.const_sub 1
  nonneg := chiSqLaw_nonneg _
  mass := fun hx => chiSqLaw_interval n le_rfl hx

/-- Section `sec:clrt`. The non-residual coordinates have law
(q, |G√q|), with q chi-square and G an independent standard normal. -/
def projectionPairLaw (k : ℕ) : Measure (ℝ × ℝ) :=
  ((gaussian (0 : Fin k → ℝ)).prod (gaussianReal 0 1)).map
    (fun p => (colSq p.1, |p.2 * Real.sqrt (colSq p.1)|))

private theorem pair_measurable (k : ℕ) :
    Measurable (fun p : (Fin k → ℝ) × ℝ => (colSq p.1, |p.2 * Real.sqrt (colSq p.1)|)) := by
  unfold colSq
  fun_prop

instance (k : ℕ) : IsProbabilityMeasure (projectionPairLaw k) :=
  (Measure.isProbabilityMeasure_map_iff (pair_measurable k).aemeasurable).mpr inferInstance

private theorem statistic_aligned_law {k : ℕ} (t : Fin k → ℝ) (j : Fin k) :
    (gaussian 0).map (fun s => statistic (s,t)) =
      (gaussian 0).map (fun s => statistic (s,aligned j (colSq t))) := by
  obtain ⟨H, hH⟩ := rotate_exists t (aligned j (colSq t)) (aligned_sq _ _).symm
  have hf : Measurable (fun s => statistic (s,aligned j (colSq t))) :=
    statistic_measurable.comp (measurable_id.prodMk measurable_const)
  have he : (gaussian 0).map (fun s => statistic (s,aligned j (colSq t))) =
      (gaussian 0).map ((fun s => statistic (s,aligned j (colSq t))) ∘ rotate H) := by
    rw [← Measure.map_map hf (rotate_measurable H), rotate_gaussian]
  rw [he]
  congr 1
  funext s
  have hsq : colSq (rotate H s) = colSq s := by
    simpa [colDot, colSq, sq] using rotate_dot H s s
  simp only [Function.comp_apply, statistic, ← hH, rotate_dot, hsq,
    show colSq (rotate H t) = colSq t by rw [hH, aligned_sq]]

private theorem statistic_aligned (s : Fin (n+1) → ℝ) {q : ℝ} (hq : 0 < q) :
    statistic (s, aligned 0 q) =
      ((q, |s 0 * Real.sqrt q|), colSq (fun i => s ((0 : Fin (n+1)).succAbove i))) := by
  have hq' : colSq (aligned (0 : Fin (n+1)) q) = q := by
    simpa [colSq, aligned, ite_pow] using Real.sq_sqrt hq.le
  have hz : colDot s (aligned 0 q) = s 0 * Real.sqrt q := by
    simp [colDot, aligned, mul_ite]
  have hs : colSq s =
      (s 0)^2 + colSq (fun i => s ((0 : Fin (n+1)).succAbove i)) :=
    Fin.sum_univ_succAbove (fun i => (s i)^2) 0
  unfold statistic
  simp only [hq', hz, hs, mul_pow, Real.sq_sqrt hq.le, mul_div_cancel_right₀ _ hq.ne',
    add_sub_cancel_left]

/-- Section `sec:clrt`. At each nonzero t the projected signed coordinate
is standard normal after alignment, and d is an independent χ²ₙ variable.
The reduced statistic records the absolute value of the cross product. -/
theorem statistic_slice (t : Fin (n+1) → ℝ) (hq : 0 < colSq t)
    {A : Set Data} (hA : MeasurableSet A) :
    gaussian 0 ((fun s => statistic (s,t)) ⁻¹' A) =
      ∫⁻ x, chiSqLaw n (Prod.mk (colSq t, |x * Real.sqrt (colSq t)|) ⁻¹' A)
        ∂gaussianReal 0 1 := by
  let q := colSq t
  let B : ℝ × (Fin n → ℝ) → Data :=
    fun p => ((q, |p.1 * Real.sqrt q|), colSq p.2)
  have hm : Measurable B := by unfold B colSq; fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e (gaussian 0)
      ((gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
      (fun _ => gaussianReal 0 1) 0
  have hs : Measurable (fun s => statistic (s,t)) :=
    statistic_measurable.comp (measurable_id.prodMk measurable_const)
  have hB : (fun s => statistic (s, aligned 0 (colSq t))) = B ∘ e :=
    funext fun s => statistic_aligned s hq
  rw [← Measure.map_apply hs hA, statistic_aligned_law t 0, hB,
    Measure.map_apply (hm.comp he.measurable) hA, Set.preimage_comp,
    he.measure_preimage (hm hA).nullMeasurableSet, Measure.prod_apply (hm hA)]
  apply lintegral_congr
  intro x
  unfold chiSqLaw
  have hM : Measurable (Prod.mk (colSq t, |x * Real.sqrt (colSq t)|) : ℝ → Data) :=
    measurable_const.prodMk measurable_id
  exact (Measure.map_apply colSq_measurable (hM hA)).symm

/-- Section `sec:dual`. Under zero means the reduced law factors as the
joint law of (q, |z|) times the residual chi-square law, with n = k−1. -/
theorem centralData_factor (n : ℕ) :
    centralData (n+1) = (projectionPairLaw (n+1)).prod (chiSqLaw n) := by
  ext A hA
  have hm := measurable_measure_prodMk_left (ν := chiSqLaw n) hA
  have h := pair_measurable (n+1)
  unfold centralData columnsLaw
  rw [Measure.map_apply statistic_measurable hA,
    Measure.prod_apply_symm (statistic_measurable hA), Measure.prod_apply hA]
  unfold projectionPairLaw
  have hm' : Measurable (fun p : (Fin (n+1) → ℝ) × ℝ =>
      chiSqLaw n (Prod.mk (colSq p.1, |p.2 * Real.sqrt (colSq p.1)|) ⁻¹' A)) := hm.comp h
  rw [lintegral_map hm h, lintegral_prod _ hm'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_colSq_ne (n := n) 0] with t ht
  have hq : 0 < colSq t :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht.symm
  exact statistic_slice t hq hA

/-- Appendix `sec:calproof`. Squaring the aligned coordinate gives χ²₁. -/
theorem chiSqLaw_one : chiSqLaw 1 = (gaussianReal 0 1).map (fun x : ℝ => x^2) := by
  have he : MeasurePreserving (Function.eval (0 : Fin 1)) (gaussian 0) (gaussianReal 0 1) :=
    measurePreserving_eval (α := fun _ : Fin 1 => ℝ) (fun _ => gaussianReal 0 1) 0
  have hs : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [← he.map_eq, Measure.map_map hs he.measurable]
  unfold chiSqLaw
  congr 1
  funext s
  simp [colSq, Function.eval]

private theorem aux_pair_law (n : ℕ) :
    (chiSqLaw 1).prod (chiSqLaw n) =
      ((gaussianReal 0 1).prod (chiSqLaw n)).map (fun p => (p.1^2, p.2)) := by
  have hs : Measurable (fun x : ℝ => x^2) := by fun_prop
  have h := Measure.map_prod_map (gaussianReal 0 1) (chiSqLaw n) hs measurable_id
  rw [Measure.map_id] at h
  rw [chiSqLaw_one]
  exact h

/-- Appendix `sec:calproof`. Real-valued cutoff for k = n+2; q is
truncated at zero to extend the rule to values outside its support. -/
def knownCritical (n : ℕ) (α q : ℝ) : ℝ :=
  Calibration.cutoff (chiCalibration n) α (max q 0)

/-- Appendix `sec:calproof`. Monotonicity implies Borel measurability. -/
theorem knownCritical_measurable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (knownCritical n α) := by
  apply Antitone.measurable
  intro q t h
  exact (Calibration.cutoff_strictAnti (chiCalibration n) hα).antitoneOn
    (le_max_right q 0) (le_max_right t 0) (max_le_max h le_rfl)

private theorem clrt_slice_iff {c : ℝ → ℝ} (hc : Measurable c)
    {q : ℝ} (hq : 0 < q) (hp : 0 < c q) (x d : ℝ) :
    (clrt c hc).reject ((q, |x*Real.sqrt q|), d) = 1 ↔
      1 < x^2 / c q + d / (q+c q) := by
  let z := |x*Real.sqrt q|
  have hz : z ^ 2 / q = x ^ 2 :=
    by rw [show z = |x*Real.sqrt q| from rfl, sq_abs, mul_pow, Real.sq_sqrt hq.le,
      mul_div_cancel_right₀ _ hq.ne']
  have he := (lr_le_iff (d + z^2/q) q z (c q) hp).trans
    (acceptance_iff _ q z (c q) (x^2) d hq hp hz.symm (by rw [hz, add_sub_cancel_right]))
  change (if c q < lrStatistic (d+z^2/q) q z then (1:ℝ) else 0) = 1 ↔ _
  have h := not_congr he
  simp only [not_le] at h
  rw [← h]
  split
  · rename_i h'
    exact iff_of_true rfl h'
  · rename_i h'
    exact iff_of_false zero_ne_one h'

private theorem conditional_as_measure (φ : Test Data) (hb : φ.Binary)
    (t : Fin (n+1) → ℝ) :
    conditionalRejection (asTest φ (n+1)) t =
      (gaussian (0 : Fin (n+1) → ℝ)).real
        ((fun s => statistic (s,t)) ⁻¹' {p | φ.reject p = 1}) := by
  let A := {p | φ.reject p = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun φ.measurable measurable_const
  have hm : Measurable (fun s => statistic (s,t)) :=
    statistic_measurable.comp (measurable_id.prodMk measurable_const)
  rw [← integral_indicator_one (hm hA)]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change φ.reject (statistic (s,t)) =
    ((fun s => statistic (s,t)) ⁻¹' A).indicator (1 : (Fin (n+1) → ℝ) → ℝ) s
  rcases hb (statistic (s,t)) with h | h <;> simp [indicator, A, h]

private theorem clrt_conditional_probability (t : Fin (n+1) → ℝ) (hq : 0 < colSq t)
    {c : ℝ → ℝ} (hc : Measurable c) (hp : 0 < c (colSq t)) :
    conditionalRejection (asTest (clrt c hc) (n+1)) t =
    ((chiSqLaw 1).prod (chiSqLaw n)).real
      {p : ℝ × ℝ | 1 < p.1 / c (colSq t) + p.2 / (colSq t + c (colSq t))} := by
  let q := colSq t
  let A := {p | (clrt c hc).reject p = 1}
  let B := {p : ℝ × ℝ | 1 < p.1 / c q + p.2 / (q + c q)}
  let f := fun p : ℝ × ℝ => (p.1^2, p.2)
  have hA : MeasurableSet A := measurableSet_eq_fun (clrt c hc).measurable measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have hf : Measurable f := by unfold f; fun_prop
  rw [conditional_as_measure _ (clrt_binary hc), measureReal_def, measureReal_def,
    statistic_slice t hq hA, aux_pair_law, Measure.map_apply hf hB, Measure.prod_apply (hf hB)]
  congr 1
  apply lintegral_congr
  intro x
  apply congrArg (chiSqLaw n)
  ext d
  exact clrt_slice_iff hc hq hp x d

/-- Section `sec:clrt`, Appendix `sec:calproof`. In every dimension n+2
and at every interior level, the actual known-covariance CLRT has conditional
size α at every fixed nonzero t. -/
theorem known_clrt_size_at (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (t : Fin (n+2) → ℝ) (hq : 0 < colSq t) :
    conditionalRejection (asTest (clrt _ (knownCritical_measurable n hα)) (n+2)) t = α := by
  have hp : 0 < knownCritical n α (colSq t) := by
    rw [knownCritical, max_eq_left hq.le]
    exact (Calibration.cutoff_spec (chiCalibration n) hα hq.le).1
  rw [clrt_conditional_probability t hq _ hp]
  simp only [knownCritical, max_eq_left hq.le]
  exact Calibration.rejection_probability (chiCalibration n) (μ := chiSqLaw 1)
    (fun _ => rfl) hα hq.le

/-- Section `sec:clrt`, equation `eq:size`. The CLRT is conditionally similar
for every mean of T. The event T = 0 is null under every such law. -/
theorem known_clrt_condSimilar (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    CondSimilar α (asTest (clrt _ (knownCritical_measurable n hα)) (n+2)) := by
  intro m
  filter_upwards [(Conditional.gaussian_ac m 0).ae_le (ae_colSq_ne (n := n+1) 0)] with t ht
  exact known_clrt_size_at n hα t
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht.symm)

/-- Section `sec:dual`. Conditional similarity implies all central moments
used by the separation argument, with arbitrary agreement set D. -/
theorem calibrated_of_condSimilar {k : ℕ} {α : ℝ} {φ : Test Data}
    (h : CondSimilar α (asTest φ k)) (D : Set Data) :
    φ.reject ∈ calibratedTests (centralData k) coordQ α D φ.reject := by
  refine ⟨φ.measurable, φ.bounds, fun _ _ => rfl, ?_⟩
  intro s hs
  have hq := coordQ_measurable hs
  have hconst : (∫ _ in coordQ ⁻¹' s, α ∂centralData k) =
      α * (centralData k).real (coordQ ⁻¹' s) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  unfold centralData
  rw [setIntegral_map hq φ.measurable.aestronglyMeasurable statistic_measurable.aemeasurable,
    setIntegral_map hq aestronglyMeasurable_const statistic_measurable.aemeasurable,
    ← integral_indicator (statistic_measurable hq), ← integral_indicator (statistic_measurable hq)]
  have hi : Integrable ((statistic ⁻¹' (coordQ ⁻¹' s)).indicator
      (fun x : Columns k => φ.reject (statistic x))) (columnsLaw 0 0) :=
    ((asTest φ k).integrable (columnsLaw 0 0)).indicator (statistic_measurable hq)
  have hi' := (integrable_const (μ := columnsLaw (k := k) 0 0) α).indicator
    (statistic_measurable hq)
  unfold columnsLaw at hi hi' ⊢
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi']
  apply integral_congr_ae
  filter_upwards [h 0] with t ht
  by_cases hts : colSq t ∈ s
  · simpa [indicator, statistic, coordQ, hts, conditionalRejection, asTest] using ht
  · simp [indicator, statistic, coordQ, hts]

/-- Section `sec:dual`. The actual CLRT and the factored central law
satisfy the feasibility hypothesis for the unrestricted agreement set. -/
theorem known_clrt_calibrated (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (D : Set Data) :
    let φ := clrt _ (knownCritical_measurable n hα)
    φ.reject ∈ calibratedTests ((projectionPairLaw (n+2)).prod (chiSqLaw (n+1)))
      coordQ α D φ.reject := by
  rw [← centralData_factor]
  exact calibrated_of_condSimilar (known_clrt_condSimilar n hα) D

/-- Appendix `sec:calproof`. Independent χ²₁ and χ²ₙ variates add to
a χ²ₙ₊₁ variate, by splitting off the first Gaussian coordinate. -/
theorem chiSqLaw_add (n : ℕ) :
    chiSqLaw (n+1) = ((chiSqLaw 1).prod (chiSqLaw n)).map (fun p => p.1 + p.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e (gaussian 0)
      ((gaussianReal 0 1).prod (gaussian (0 : Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
      (fun _ => gaussianReal 0 1) 0
  have hsum : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  have hs : Measurable (fun x : ℝ => x^2) := by fun_prop
  rw [chiSqLaw_one]
  change (gaussian (0 : Fin (n+1) → ℝ)).map colSq =
    (((gaussianReal 0 1).map (fun x : ℝ => x^2)).prod
      ((gaussian (0 : Fin n → ℝ)).map colSq)).map (fun p => p.1 + p.2)
  rw [Measure.map_prod_map _ _ hs colSq_measurable, ← he.map_eq,
    Measure.map_map (hs.prodMap colSq_measurable) he.measurable,
    Measure.map_map hsum ((hs.prodMap colSq_measurable).comp he.measurable)]
  congr 1
  funext s
  exact Fin.sum_univ_succAbove (fun i => (s i)^2) 0

/-- Section `sec:clrt`. At q = 0 the same calibration equation gives the
1−α quantile of the total chi-square law in dimension n+2. -/
theorem knownCritical_zero (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    (chiSqLaw (n+2)).real (Iic (knownCritical n α 0)) = 1-α := by
  let c := Calibration.cutoff (chiCalibration n) α 0
  obtain ⟨hc, he⟩ := Calibration.cutoff_spec (chiCalibration n) hα (le_refl (0:ℝ))
  rw [zero_add, Calibration.M_eq_probability (chiCalibration n)
    (μ := chiSqLaw 1) (fun _ => rfl) hc] at he
  have hsum : Measurable (fun p : ℝ × ℝ => p.1+p.2) := by fun_prop
  have hA : (fun p : ℝ × ℝ => p.1+p.2) ⁻¹' Iic c =
      {p : ℝ × ℝ | p.1/c + p.2/c ≤ 1} := by
    ext p
    change p.1+p.2 ≤ c ↔ p.1/c + p.2/c ≤ 1
    rw [← add_div, div_le_one hc]
  rw [knownCritical, max_self, chiSqLaw_add (n+1), measureReal_def,
    Measure.map_apply hsum measurableSet_Iic, hA]
  exact he

/-- Section `sec:clrt`. The size identity extends to the chosen q = 0
version of the conditional test even though T = 0 has probability zero. -/
theorem known_clrt_size_zero (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (t : Fin (n+2) → ℝ) (hq : colSq t = 0) :
    conditionalRejection (asTest (clrt _ (knownCritical_measurable n hα)) (n+2)) t = α := by
  let c := knownCritical n α 0
  let A := Ioi c
  have hm : MeasurableSet A := measurableSet_Ioi
  have h : (chiSqLaw (n+2)).real A = α := by
    unfold A c
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, knownCritical_zero n hα]
    ring
  have hs : ((fun s => (asTest (clrt _ (knownCritical_measurable n hα)) (n+2)).reject (s,t))) =
      (colSq ⁻¹' A).indicator (1 : (Fin (n+2) → ℝ) → ℝ) := by
    funext s
    rw [clrt_reject, lr_zero_q s t hq, hq]
    simp [indicator, A, c]
  unfold conditionalRejection
  rw [hs, integral_indicator_one (colSq_measurable hm)]
  rw [chiSqLaw, measureReal_def, Measure.map_apply colSq_measurable hm] at h
  exact h

end CLRT
