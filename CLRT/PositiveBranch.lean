module

public import CLRT.ImplicitGraphCalib
public import CLRT.CalibrationPath

/-!
# The positive real branch of the acceptance equation

Appendix B.1, `lem:exact`. Conditioning in either order identifies the
two marginal limits. We parameterize the whole positive level by c>c_*,
including the part with X<c that lies beyond the observed q range.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace CLRT
open Calibration

theorem residual_cdf (n : ℕ) (x : ℝ) :
    (chiSqLaw (n+1)).real (Iic x) = 1 - Rearrange.tail (chiSqLaw (n+1)) x := by
  rw [Rearrange.tail_eq, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

theorem residual_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    (chiSqLaw (n+1)).real (Iic x) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  have hn : ∀ᵐ y ∂chiSqLaw (n+1), y ≠ 0 := by rw [ae_iff]; simp
  have hp : ∀ᵐ y ∂chiSqLaw (n+1), x < y :=
    ((chiSqLaw_nonneg _).and hn).mono fun _ h => hx.trans_lt (h.1.lt_of_ne h.2.symm)
  rw [ae_iff] at hp
  simpa only [not_lt, Iic] using hp

/-- The reversed conditioning law integrates over χ²₁ and uses the CDF
of χ²ₙ₊₁. Its marginal quantile is X₋ in Appendix B.1. -/
def residualCalibration (n : ℕ) : Law (chiSqLaw 1) where
  F x := (chiSqLaw (n+1)).real (Iic x)
  continuous := by
    have htail : Continuous (Rearrange.tail (chiSqLaw (n+1))) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h : ContinuousOn (Rearrange.tail (chiSqLaw (n+1))) (Ici (x-1)) :=
        (integrable_const (1:ℝ) (μ := chiSqLaw (n+1))).integrableOn.continuousOn_Ici_primitive_Ioi
      exact h.continuousAt (Ici_mem_nhds (by linarith))
    simp_rw [residual_cdf]
    exact continuous_const.sub htail
  zero := residual_zero n
  strict := by
    intro x hx y hy hxy
    simp only [residual_cdf]
    exact sub_lt_sub_left (chiSqLaw_tail_strict n hx hy hxy) 1
  tail := by
    have ht : Tendsto (Rearrange.tail (chiSqLaw (n+1))) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero (μ := chiSqLaw (n+1)) (f := fun _ => (1 : ℝ)) tendsto_id
    simp_rw [residual_cdf]
    simpa using ht.const_sub 1
  nonneg := chiSqLaw_nonneg _
  mass := fun hx => chiSqLaw_interval 0 le_rfl hx


/-- Appendix B.1. Conditioning the acceptance event on χ²₁ gives
the same probability as conditioning on the independent residual. -/
theorem M_swap (n : ℕ) {c X : ℝ} (hc : 0 < c) (hX : 0 < X) :
    M (chiCalibration n) c X = M (residualCalibration n) X c := by
  rw [M_eq_probability (μ := chiSqLaw 1) _ (fun _ => rfl) hc,
    M_eq_probability (μ := chiSqLaw (n+1)) _ (fun _ => rfl) hX]
  have h : MeasurePreserving Prod.swap ((chiSqLaw 1).prod (chiSqLaw (n+1)))
      ((chiSqLaw (n+1)).prod (chiSqLaw 1)) := ⟨measurable_swap, Measure.prod_swap⟩
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 / X + p.2 / c ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← h.measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext p
  simp [add_comm]

private theorem first_continuous {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (P : Law ν) (hf : ∀ x, P.F x = μ.real (Iic x)) (X : ℝ) :
    Continuous (fun c => M P c X) := by
  have hm (c : ℝ) : AEStronglyMeasurable (fun d => P.F (c * (1-d/X))) ν :=
    (P.continuous.comp (show Continuous (fun d : ℝ => c * (1-d/X)) by fun_prop)).aestronglyMeasurable
  have hb (x : ℝ) : ‖P.F x‖ ≤ 1 := by
    rw [hf, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  unfold M
  exact continuous_of_dominated (bound := fun _ => 1) hm
    (fun _ => Eventually.of_forall fun _ => hb _) (integrable_const _)
    (Eventually.of_forall fun d => P.continuous.comp (continuous_id.mul continuous_const))

/-- Appendix B.1, `lem:exact`. Whenever c>c_*, the positive
acceptance equation admits a unique solution X. -/
theorem exists_unique_axis (n : ℕ) {α c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hm : 1-α < (chiSqLaw 1).real (Iic c)) :
    ∃! X : ℝ, 0 < X ∧ M (chiCalibration n) c X = 1-α := by
  have ht := (tendsto_marginal (chiCalibration n) c).eventually_const_lt hm
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and ht).exists
  have h₀ : M (residualCalibration n) 0 c = 0 := by
    simp only [M, zero_mul, (residualCalibration n).zero le_rfl, integral_zero]
  rw [M_swap n hc hb] at hb'
  have h := first_continuous (μ := chiSqLaw (n+1)) (residualCalibration n) (fun _ => rfl) c
  obtain ⟨X,hX,hX'⟩ := intermediate_value_Ioo hb.le h.continuousOn
    (show 1-α ∈ Ioo _ _ from ⟨h₀.trans_lt (sub_pos.mpr hα.2),hb'⟩)
  have he := (M_swap n hc hX.1).trans hX'
  exact ⟨X,⟨hX.1,he⟩, fun _ hy =>
    (strict_second (chiCalibration n) hc).injOn hy.1 hX.1 (hy.2.trans he.symm)⟩

/-- The positive solution X(c). Its value outside the domain is unused. -/
def positiveAxis (n : ℕ) (α c : ℝ) : ℝ := by
  classical
  exact if h : ∃ X : ℝ, 0 < X ∧ M (chiCalibration n) c X = 1-α then h.choose else 0

theorem positiveAxis_spec (n : ℕ) {α c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hm : 1-α < (chiSqLaw 1).real (Iic c)) :
    0 < positiveAxis n α c ∧ M (chiCalibration n) c (positiveAxis n α c) = 1-α := by
  have h := (exists_unique_axis n hα hc hm).exists
  unfold positiveAxis
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem axis_above (n : ℕ) {α c₀ c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc₀ : 0 < c₀) (he : (chiSqLaw 1).real (Iic c₀) = 1-α) (hc : c₀ < c) :
    0 < positiveAxis n α c ∧ M (chiCalibration n) c (positiveAxis n α c) = 1-α :=
  positiveAxis_spec n hα (hc₀.trans hc)
    (he.symm.trans_lt ((chiCalibration n).strict hc₀.le (hc₀.trans hc).le hc))

/-- Continuity on the whole half-line c>c_* follows by bracketing
the current axis with two fixed positive axes. -/
theorem positiveAxis_continuous (n : ℕ) {α c₀ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc₀ : 0 < c₀) (he : (chiSqLaw 1).real (Iic c₀) = 1-α) :
    ContinuousOn (positiveAxis n α) (Ioi c₀) := by
  intro c hc
  have hm (X : ℝ) : Tendsto (fun v => M (chiCalibration n) v X)
      (𝓝[Ioi c₀] c) (𝓝 (M (chiCalibration n) c X)) := by
    exact ((first_continuous (μ := chiSqLaw 1) (chiCalibration n) (fun _ => rfl) X).tendsto c
      ).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ v in 𝓝[Ioi c₀] c, c₀ < v := self_mem_nhdsWithin
  obtain ⟨hX,hc'⟩ := axis_above n hα hc₀ he hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : 0 < a
    · have hl : M (chiCalibration n) c a < 1-α :=
        (strict_second _ (hc₀.trans hc) h hX ha).trans_eq hc'
      filter_upwards [hs, (hm a).eventually_lt_const hl] with v hv hv'
      obtain ⟨hy,hy'⟩ := axis_above n hα hc₀ he hv
      exact ((strict_second _ (hc₀.trans hv)).lt_iff_lt h hy).mp (hv'.trans_eq hy'.symm)
    · exact hs.mono fun v hv => lt_of_le_of_lt (not_lt.mp h) (axis_above n hα hc₀ he hv).1
  · intro b hb
    have h := hX.trans hb
    have hu : 1-α < M (chiCalibration n) c b :=
      hc'.symm.trans_lt (strict_second _ (hc₀.trans hc) hX h hb)
    filter_upwards [hs, (hm b).eventually_const_lt hu] with v hv hv'
    obtain ⟨hy,hy'⟩ := axis_above n hα hc₀ he hv
    exact ((strict_second _ (hc₀.trans hv)).lt_iff_lt hy h).mp (hy'.trans_lt hv')

/-- Appendix B.1. The second axis converges to the residual quantile X₋,
because fixing X and letting c grow removes the first constraint. -/
theorem positiveAxis_limit (n : ℕ) {α X₀ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hX₀ : 0 < X₀) (h₀ : (chiSqLaw (n+1)).real (Iic X₀) = 1-α) :
    Tendsto (positiveAxis n α) atTop (𝓝 X₀) := by
  obtain ⟨c₀,⟨hc₀,he⟩,_⟩ := exists_unique_marginal (chiCalibration n) hα
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop c₀] with c hc
    obtain ⟨hx,hx'⟩ := axis_above n hα hc₀ he hc
    have hp := hc₀.trans hc
    rw [M_swap n hp hx] at hx'
    have h := hx'.symm.trans_lt (below_marginal (residualCalibration n) hx hp)
    exact ha.trans (((residualCalibration n).strict.lt_iff_lt hX₀.le hx.le).mp
      (h₀.trans_lt h))
  · intro b hb
    have h := hX₀.trans hb
    have hu := h₀.symm.trans_lt ((residualCalibration n).strict hX₀.le h.le hb)
    filter_upwards [eventually_gt_atTop c₀,
      (tendsto_marginal (residualCalibration n) b).eventually_const_lt hu] with c hc hc'
    obtain ⟨hx,hx'⟩ := axis_above n hα hc₀ he hc
    have hp := hc₀.trans hc
    rw [← M_swap n hp h] at hc'
    exact ((strict_second _ hp).lt_iff_lt hx h).mp (hx'.trans_lt hc')

/-- All positive real semiaxis pairs with acceptance probability 1−α,
viewed inside the complex level set. -/
def PositiveBranch (n : ℕ) (α : ℝ) : Set (ℂ × ℂ) :=
  {p | ∃ c X : ℝ, 0 < c ∧ 0 < X ∧ M (chiCalibration n) c X = 1-α ∧
    p = (↑(Real.sqrt c), ↑(Real.sqrt X))}

theorem rootPair_positiveBranch (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    MapsTo (rootPair n α) (Ioi 0) (PositiveBranch n α) := by
  intro q hq
  have hp : 0 < q := hq
  obtain ⟨hc,he⟩ := cutoff_spec (chiCalibration n) hα hp.le
  exact ⟨_,_,hc,add_pos hp hc,he,by simp only [rootPair, knownCritical, max_eq_left hp.le]⟩

theorem positiveAxis_mem (n : ℕ) {α c₀ c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc₀ : 0 < c₀) (he : (chiSqLaw 1).real (Iic c₀) = 1-α) (hc : c₀ < c) :
    (↑(Real.sqrt c), ↑(Real.sqrt (positiveAxis n α c))) ∈ PositiveBranch n α := by
  obtain ⟨hX,hX'⟩ := axis_above n hα hc₀ he hc
  exact ⟨_,_,hc₀.trans hc,hX,hX',rfl⟩

/-- The whole positive branch is connected, including the part X<c. -/
theorem positiveBranch_preconnected (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    IsPreconnected (PositiveBranch n α) := by
  obtain ⟨c₀,⟨hc₀,he⟩,_⟩ := exists_unique_marginal (chiCalibration n) hα
  let f : ℝ → ℂ × ℂ := fun c => (↑(Real.sqrt c), ↑(Real.sqrt (positiveAxis n α c)))
  have hf : ContinuousOn f (Ioi c₀) := by
    have := positiveAxis_continuous n hα hc₀ he
    unfold f
    fun_prop
  have hs : PositiveBranch n α = f '' Ioi c₀ := by
    ext p
    constructor
    · rintro ⟨c,X,hc,hX,hX',rfl⟩
      have h := he.trans_lt (hX'.symm.trans_lt (below_marginal (chiCalibration n) hc hX))
      have hv := ((chiCalibration n).strict.lt_iff_lt hc₀.le hc.le).mp h
      obtain ⟨hx,hx'⟩ := axis_above n hα hc₀ he hv
      have hu := (strict_second _ hc).injOn hx hX (hx'.trans hX'.symm)
      exact ⟨c,hv,by simp only [f,hu]⟩
    · rintro ⟨c,hc,rfl⟩
      exact positiveAxis_mem n hα hc₀ he hc
  rw [hs]
  exact isPreconnected_Ioi.image f hf

/-- The entire positive branch belongs to the regular part of every
holomorphic extension matching the positive-real acceptance law. -/
theorem positiveBranch_regular (n : ℕ) (α : ℝ) {F : ℂ × ℂ → ℂ}
    (hm : ∀ z w : ℝ, 0 < z → 0 < w →
      F (z,w) = ↑(M (chiCalibration n) (z^2) (w^2)))
    (ha : AnalyticOnNhd ℂ F (PositiveBranch n α)) :
    ∀ p ∈ PositiveBranch n α, F p = ↑(1-α) ∧ deriv (fun w => F (p.1,w)) p.2 ≠ 0 := by
  rintro p hp
  have h := ha p hp
  obtain ⟨c,X,hc,hX,he,rfl⟩ := hp
  have hz := Real.sqrt_pos_of_pos hc
  have hw := Real.sqrt_pos_of_pos hX
  exact ⟨by rw [hm _ _ hz hw,Real.sq_sqrt hc.le,Real.sq_sqrt hX.le,he],
    deriv_calibration_ne_zero n hm hz hw h⟩

/-- The real part of the continuation provides the initial chart family
in `zeros_on_branch`. -/
theorem positiveBranch_localGraphs (n : ℕ) (α : ℝ) {F : ℂ × ℂ → ℂ}
    (hm : ∀ z w : ℝ, 0 < z → 0 < w →
      F (z,w) = ↑(M (chiCalibration n) (z^2) (w^2)))
    (ha : AnalyticOnNhd ℂ F (PositiveBranch n α)) :
    LocalGraphs (PositiveBranch n α) :=
  localGraphs_of_regular ha (fun p hp => (positiveBranch_regular n α hm ha p hp).1)
    (fun p hp => (positiveBranch_regular n α hm ha p hp).2)

end CLRT
