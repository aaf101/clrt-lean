module

public import CLRT.Swap

/-!
# Transfers with overlapping conditional support

For the bounded-prior part of Appendix B.2 we need transfers supported in
arbitrarily small neighborhoods, with positive mass independent of the
prior index. Weighting each transfer by the conditional probability of
the opposite neighborhood balances the q marginal without a density
calculation on signed z.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace CLRT
namespace LocalSwap

open Conditional (gaussian)

private def coords (r : ℝ × ℝ × ℝ) : Data :=
  ((r.1, |r.2.1 * Real.sqrt r.1|), r.2.2)

private theorem continuous_coords : Continuous coords := by
  unfold coords
  fun_prop

private def aux (n : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (chiSqLaw (n+1))

private instance (n : ℕ) : IsProbabilityMeasure (aux n) := by
  unfold aux
  infer_instance

private theorem joint (n : ℕ) :
    centralData (n+2) = ((chiSqLaw (n+2)).prod (aux n)).map coords := by
  let m := gaussian (0 : Fin (n+2) → ℝ)
  let g := gaussianReal 0 1
  let d := chiSqLaw (n+1)
  let f (p : (Fin (n+2) → ℝ) × ℝ) := (colSq p.1, |p.2 * Real.sqrt (colSq p.1)|)
  have hf : Measurable f := by unfold f colSq; fun_prop
  have hq : Measurable (colSq (ι := Fin (n+2))) := by unfold colSq; fun_prop
  rw [centralData_factor (n+1)]
  change ((m.prod g).map f).prod d = ((m.map colSq).prod (g.prod d)).map coords
  have hl := Measure.map_prod_map (m.prod g) d hf (measurable_id (α := ℝ))
  rw [Measure.map_id] at hl
  have hr := Measure.map_prod_map m (g.prod d) hq (measurable_id (α := ℝ × ℝ))
  rw [Measure.map_id] at hr
  rw [hl, hr, Measure.map_map continuous_coords.measurable (hq.prodMap measurable_id),
    ← (measurePreserving_prodAssoc m g d).map_eq,
    Measure.map_map (continuous_coords.measurable.comp (hq.prodMap measurable_id))
      MeasurableEquiv.prodAssoc.measurable]
  rfl

private def slice (n : ℕ) (U : Set Data) (q : ℝ) :=
  (aux n).real (Prod.mk q ⁻¹' (coords ⁻¹' U))

private theorem slice_measurable (n : ℕ) {U : Set Data} (hu : MeasurableSet U) :
    Measurable (slice n U) :=
  (measurable_measure_prodMk_left (ν := aux n) (continuous_coords.measurable hu)).ennreal_toReal

private theorem slice_bound (n : ℕ) (U : Set Data) (q : ℝ) :
    slice n U q ∈ Icc (0:ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  apply le_trans (measureReal_mono (μ := aux n) (subset_univ _))
  exact probReal_univ.le

private def weight (n : ℕ) {U V : Set Data} (hu : MeasurableSet U) (hv : MeasurableSet V) :
    Test Data where
  reject := U.indicator (fun p => slice n V (coordQ p))
  measurable := ((slice_measurable n hv).comp coordQ_measurable).indicator hu
  bounds p := by
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp]
      exact slice_bound n V _
    · rw [indicator_of_notMem hp]
      exact ⟨le_rfl,zero_le_one⟩

private theorem weight_integral (n : ℕ) {U V : Set Data}
    (hu : MeasurableSet U) (hv : MeasurableSet V) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ p in coordQ ⁻¹' s, (weight n hu hv).reject p ∂centralData (n+2)) =
      ∫ q in s, slice n U q * slice n V q ∂chiSqLaw (n+2) := by
  have ht : coords ⁻¹' (coordQ ⁻¹' s) = s ×ˢ univ := by ext p; simp [coords, coordQ]
  have hi : Integrable (fun r => (weight n hu hv).reject (coords r))
      (((chiSqLaw (n+2)).restrict s).prod (aux n)) := by
    refine Integrable.of_bound
      ((weight n hu hv).measurable.comp continuous_coords.measurable).aestronglyMeasurable
      (1 : ℝ) (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((weight n hu hv).bounds _).1]
    exact ((weight n hu hv).bounds _).2
  rw [joint n, setIntegral_map (coordQ_measurable hs)
    ((weight n hu hv).measurable.aestronglyMeasurable) continuous_coords.measurable.aemeasurable,
    ht, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  let T := Prod.mk q ⁻¹' (coords ⁻¹' U)
  have hT : MeasurableSet T :=
    (measurable_const.prodMk measurable_id) (continuous_coords.measurable hu)
  have he : (fun y => (weight n hu hv).reject (coords (q,y))) =
      T.indicator (fun _ => slice n V q) := by
    funext y
    simp only [weight]
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, indicator_of_mem (show coords (q,y) ∈ U from hy)]
      rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (show coords (q,y) ∉ U from hy)]
  dsimp only
  rw [he, integral_indicator hT, setIntegral_const, smul_eq_mul]
  rfl

private theorem chi_nhds (n : ℕ) {q : ℝ} (hq : 0 < q) {U : Set ℝ} (hu : U ∈ 𝓝 q) :
    0 < chiSqLaw (n+1) U := by
  obtain ⟨a,b,⟨ha,hb⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hi : max 0 a < b := max_lt (hq.trans hb) (ha.trans hb)
  exact (chiSqLaw_interval n (le_max_left _ _) hi).trans_le
    (measure_mono ((Ioo_subset_Ioo_left (le_max_right _ _)).trans h))

private theorem aux_nhds (n : ℕ) {z d : ℝ} (hd : 0 < d)
    {V : Set (ℝ × ℝ)} (hv : V ∈ 𝓝 (z,d)) : 0 < aux n V := by
  obtain ⟨U,hu,W,hw,h⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨A,ha,ho,hz⟩ := mem_nhds_iff.mp hu
  have hg : 0 < gaussianReal 0 1 U :=
    ((gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
      (ho.measure_pos volume ⟨z,hz⟩)).trans_le (measure_mono ha)
  apply lt_of_lt_of_le _ (measure_mono h)
  rw [aux, Measure.prod_prod]
  exact ENNReal.mul_pos hg.ne' (chi_nhds _ hd hw).ne'

private theorem positive_slice (n : ℕ) {p : Data} {U : Set Data}
    (hq : 0 < coordQ p) (hz : 0 ≤ p.1.2) (hd : 0 < p.2) (ho : IsOpen U) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 (coordQ p), 0 < slice n U q := by
  let a := p.1.2 / Real.sqrt (coordQ p)
  have he : coords (coordQ p, a, p.2) = p := by
    simp only [coords, a, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq).ne', abs_of_nonneg hz]
    rfl
  have h := (ho.preimage continuous_coords).mem_nhds (show (coordQ p, a, p.2) ∈ coords ⁻¹' U
    from he.symm ▸ hp)
  obtain ⟨I,hi,V,hv,hsub⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hi] with q hq'
  have he' : V ⊆ Prod.mk q ⁻¹' (coords ⁻¹' U) :=
    fun y hy => hsub (show (q,y) ∈ I ×ˢ V from ⟨hq',hy⟩)
  exact ENNReal.toReal_pos ((aux_nhds n hd hv).trans_le (measure_mono he')).ne'
    (measure_ne_top _ _)

private theorem weight_pos (n : ℕ) {p₁ p₂ : Data} {U₁ U₂ : Set Data}
    (hq : 0 < coordQ p₁) (he : coordQ p₁ = coordQ p₂)
    (hz₁ : 0 ≤ p₁.1.2) (hz₂ : 0 ≤ p₂.1.2)
    (hd₁ : 0 < p₁.2) (hd₂ : 0 < p₂.2)
    (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hp₁ : p₁ ∈ U₁) (hp₂ : p₂ ∈ U₂) :
    0 < ∫ p, (weight n ho₁.measurableSet ho₂.measurableSet).reject p ∂centralData (n+2) := by
  have hi := weight_integral n ho₁.measurableSet ho₂.measurableSet MeasurableSet.univ
  rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at hi
  rw [hi]
  have hnn (q : ℝ) : 0 ≤ slice n U₁ q * slice n U₂ q :=
    mul_nonneg (slice_bound n U₁ q).1 (slice_bound n U₂ q).1
  have hi' : Integrable (fun q => slice n U₁ q * slice n U₂ q) (chiSqLaw (n+2)) := by
    refine Integrable.of_bound ((slice_measurable n ho₁.measurableSet).mul
      (slice_measurable n ho₂.measurableSet)).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn q)]
    exact (mul_le_of_le_one_left (slice_bound n U₂ q).1
      (slice_bound n U₁ q).2).trans (slice_bound n U₂ q).2
  apply (integral_pos_iff_support_of_nonneg hnn hi').mpr
  apply chi_nhds _ hq
  have h₂ := positive_slice n (hq.trans_eq he) hz₂ hd₂ ho₂ hp₂
  rw [← he] at h₂
  change ∀ᶠ q in 𝓝 (coordQ p₁), slice n U₁ q * slice n U₂ q ≠ 0
  filter_upwards [positive_slice n hq hz₁ hd₁ ho₁ hp₁, h₂] with q hu hv
  exact (mul_pos hu hv).ne'

private theorem weight_zero (n : ℕ) {U V : Set Data}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (p : Data) (hp : p ∉ U) :
    (weight n hu hv).reject p = 0 := by
  simp only [weight, indicator_of_notMem hp]

end LocalSwap

open LocalSwap in
/-- `eq:swap`, `sec:escape`. Take any two open neighborhoods that permit
opposite decisions at a common positive q. The standardized central law
admits a balanced transfer of strictly positive mass supported there.
Each neighborhood is weighted by the conditional probability of the
other, so no choice of a signed square root of z² is required. -/
theorem local_swap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ : ℝ)
    {p₁ p₂ : Data} {U₁ U₂ : Set Data}
    (hq : 0 < coordQ p₁) (he : coordQ p₁ = coordQ p₂)
    (hz₁ : 0 ≤ p₁.1.2) (hz₂ : 0 ≤ p₂.1.2)
    (hd₁ : 0 < p₁.2) (hd₂ : 0 < p₂.2)
    (ho₁ : IsOpen U₁) (ho₂ : IsOpen U₂)
    (hp₁ : p₁ ∈ U₁) (hp₂ : p₂ ∈ U₂)
    (ha : ∀ x ∈ U₁, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 0)
    (hr : ∀ x ∈ U₂, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 1) :
    ∃ S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα),
      0 < (∫ x, S.add.reject x ∂centralData (n+2)) ∧
      (∀ x, x ∉ U₁ → S.add.reject x = 0) ∧ (∀ x, x ∉ U₂ → S.remove.reject x = 0) := by
  have h₁ := ho₁.measurableSet
  have h₂ := ho₂.measurableSet
  refine ⟨⟨weight n h₁ h₂, weight n h₂ h₁, ?_, ?_, ?_, ?_⟩,
    weight_pos n hq he hz₁ hz₂ hd₁ hd₂ ho₁ ho₂ hp₁ hp₂,
    weight_zero n h₁ h₂, weight_zero n h₂ h₁⟩
  · intro x
    by_cases hx : x ∈ U₁
    · rw [(ha x hx).2, sub_zero]
      exact ((weight n h₁ h₂).bounds x).2
    rw [weight_zero _ _ _ _ hx]
    exact sub_nonneg.mpr ((knownRule n hα).bounds x).2
  · intro x
    by_cases hx : x ∈ U₂
    · rw [(hr x hx).2]
      exact ((weight n h₂ h₁).bounds x).2
    rw [weight_zero _ _ _ _ hx]
    exact ((knownRule n hα).bounds x).1
  · intro x hx
    exact ⟨weight_zero _ _ _ _ fun h => (ha x h).1 hx,
      weight_zero _ _ _ _ fun h => (hr x h).1 hx⟩
  · intro s hs
    rw [weight_integral _ _ _ hs, weight_integral _ _ _ hs]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end CLRT
