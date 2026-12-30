module

public import CLRT.BoxMassCell

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CLRT.Scale

def cellSlice (n : ℕ) (a d r : ℝ) :=
  (gaussianReal 0 1).real (abs ⁻¹' Ioc a (a+r)) * (chiSqLaw (n+1)).real (Ioc d (d+r))

private theorem projection_mass (k : ℕ) {q : ℝ} (hq : 0 < q) (a r : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (projectionPairLaw k).real
      {p | p.1 ∈ Ioc q (q+r) ∩ s ∧ p.2 / Real.sqrt p.1 ∈ Ioc a (a+r)} =
      (chiSqLaw k).real (Ioc q (q+r) ∩ s) * (gaussianReal 0 1).real (abs ⁻¹' Ioc a (a+r)) := by
  let f (p : (Fin k → ℝ) × ℝ) := (colSq p.1, |p.2 * Real.sqrt (colSq p.1)|)
  let U := {p : ℝ × ℝ | p.1 ∈ Ioc q (q+r) ∩ s ∧ p.2 / Real.sqrt p.1 ∈ Ioc a (a+r)}
  have hf : Measurable f := by unfold f colSq; fun_prop
  have hu : MeasurableSet U := (measurable_fst (measurableSet_Ioc.inter hs)).inter
    ((show Measurable (fun p : ℝ × ℝ => p.2 / Real.sqrt p.1) by fun_prop) measurableSet_Ioc)
  have he : f ⁻¹' U = (colSq ⁻¹' (Ioc q (q+r) ∩ s)) ×ˢ (abs ⁻¹' Ioc a (a+r)) := by
    ext p
    simp only [mem_preimage, U, f, mem_ofPred_eq, mem_prod]
    refine and_congr_right fun h => ?_
    have hp : 0 < colSq p.1 := hq.trans h.1.1
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne']
  rw [projectionPairLaw,Measure.real_def,Measure.map_apply hf hu,he,
    ← Measure.real_def,measureReal_prod_prod,chiSqLaw,Measure.real_def,Measure.real_def,Measure.real_def,
    Measure.map_apply (show Measurable (colSq (ι := Fin k)) by unfold colSq; fun_prop)
      (measurableSet_Ioc.inter hs)]

/-- The null mass factorizes even after restricting the q marginal. -/
theorem cell_mass (n : ℕ) {q : ℝ} (hq : 0 < q) (a d r : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (centralData (n+2)).real (cell q a d r ∩ coordQ ⁻¹' s) =
    (chiSqLaw (n+2)).real (Ioc q (q+r) ∩ s) * cellSlice n a d r := by
  have he : cell q a d r ∩ coordQ ⁻¹' s =
      {p : ℝ × ℝ | p.1 ∈ Ioc q (q+r) ∩ s ∧ p.2 / Real.sqrt p.1 ∈ Ioc a (a+r)} ×ˢ
      Ioc d (d+r) := by
    ext x
    simp only [cell,mem_inter_iff,mem_prod,mem_ofPred_eq,mem_preimage,coordQ]
    tauto
  rw [he,centralData_factor (n+1),measureReal_prod_prod,projection_mass _ hq _ _ hs,
    mul_assoc]
  rfl


variable {n : ℕ} {M q a d r : ℝ}

private def transfer (q : ℝ) (hM : 0 < M) (hm : M ≤ cellSlice n a d r) : Test Data where
  reject := (cell q a d r).indicator (fun _ => M / cellSlice n a d r)
  measurable := measurable_const.indicator (measurableSet_cell _ _ _ _)
  bounds x := by
    by_cases h : x ∈ cell q a d r
    · rw [indicator_of_mem h]
      exact ⟨(div_pos hM (hM.trans_le hm)).le, (div_le_one (hM.trans_le hm)).mpr hm⟩
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩

private theorem transfer_support (hM : 0 < M) (hm : M ≤ cellSlice n a d r) (x : Data)
    (hx : (transfer q hM hm).reject x ≠ 0) : x ∈ cell q a d r := by
  by_contra h
  exact hx (indicator_of_notMem h (fun _ => M / cellSlice n a d r))

private theorem transfer_integral (hq : 0 < q) (hM : 0 < M) (hm : M ≤ cellSlice n a d r)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in coordQ ⁻¹' s, (transfer q hM hm).reject x ∂centralData (n+2)) =
    (chiSqLaw (n+2)).real (Ioc q (q+r) ∩ s) * M := by
  simp only [transfer]
  rw [integral_indicator (measurableSet_cell _ _ _ _),setIntegral_const,
    measureReal_restrict_apply (measurableSet_cell _ _ _ _),cell_mass n hq a d r hs,
    smul_eq_mul,mul_assoc,mul_div_cancel₀ _ (hM.trans_le hm).ne']

/-- Equalize q marginals by moving a constant fraction of each slice.
This loses no second exponential factor from the opposite cell. -/
theorem cell_swap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ : ℝ) {a' d' : ℝ}
    (hq : 0 < q) (hM : 0 < M) (hm : M ≤ cellSlice n a d r)
    (hm' : M ≤ cellSlice n a' d' r)
    (hu : ∀ x ∈ cell q a d r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 0)
    (hv : ∀ x ∈ cell q a' d' r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = 1) :
    ∃ S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα),
      (∫ x, S.add.reject x ∂centralData (n+2)) = (chiSqLaw (n+2)).real (Ioc q (q+r)) * M ∧
      (∀ x, S.add.reject x ≠ 0 → x ∈ cell q a d r) ∧
      (∀ x, S.remove.reject x ≠ 0 → x ∈ cell q a' d' r) := by
  refine ⟨⟨transfer q hM hm, transfer q hM hm', ?_, ?_, ?_, ?_⟩,?_,
    transfer_support hM hm,transfer_support hM hm'⟩
  · intro x
    by_cases h : (transfer q hM hm).reject x = 0
    · rw [h]
      exact sub_nonneg.mpr ((knownRule n hα).bounds x).2
    rw [(hu x (transfer_support hM hm x h)).2, sub_zero]
    exact ((transfer q hM hm).bounds x).2
  · intro x
    by_cases h : (transfer q hM hm').reject x = 0
    · rw [h]
      exact ((knownRule n hα).bounds x).1
    rw [(hv x (transfer_support hM hm' x h)).2]
    exact ((transfer q hM hm').bounds x).2
  · intro x hx
    exact ⟨by_contra fun h => (hu x (transfer_support hM hm x h)).1 hx,
      by_contra fun h => (hv x (transfer_support hM hm' x h)).1 hx⟩
  · intro s hs
    rw [transfer_integral hq hM hm hs,transfer_integral hq hM hm' hs]
  · simpa only [preimage_univ,Measure.restrict_univ,inter_univ] using
      transfer_integral hq hM hm MeasurableSet.univ

end CLRT.Scale

