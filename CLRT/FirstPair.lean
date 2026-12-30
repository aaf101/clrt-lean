module

public import CLRT.OracleProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CLRT.FirstOrder
open Conditional (gaussian)

private theorem split_axis {n : ℕ} (i : Fin (n + 1)) (s : ℝ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
      (gaussian (Pi.single i s)) ((gaussianReal s 1).prod (gaussian (0 : Fin n → ℝ))) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
    (fun j => gaussianReal ((Pi.single i s : Fin (n + 1) → ℝ) j) 1) i
  simpa [gaussian, Pi.single_apply, Fin.succAbove_ne] using h

private theorem build_column {n : ℕ} (u : Fin (n+1) → ℝ) (hu : colSq u = 1) :
    ∃ F : ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ), ∀ s : ℝ,
      MeasurePreserving F ((gaussianReal s 1).prod (gaussian 0)) (gaussian (s • u)) := by
  let j : Fin (n+1) := 0
  have he : colSq (Pi.single j 1) = colSq u := by
    rw [hu]
    simp [colSq, Pi.single_apply, ite_pow]
  obtain ⟨H, hH⟩ := rotate_exists _ _ he
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
  refine ⟨rotate H ∘ e.symm, fun s => ?_⟩
  have hs : Pi.single j s = s • (Pi.single j 1 : Fin (n+1) → ℝ) := by
    funext i
    simp [Pi.single_apply]
  have hp : MeasurePreserving (rotate H) (gaussian (Pi.single j s)) (gaussian (s • u)) := by
    refine ⟨rotate_measurable H, ?_⟩
    rw [rotate_shift, hs, rotate_smul, hH]
  exact hp.comp (MeasurePreserving.symm e (split_axis j s))

private theorem lift_test {n : ℕ} (u : Fin (n+1) → ℝ) (hu : colSq u = 1)
    (m : Fin (n+1) → ℝ) (ψ : Test (Columns (n+1))) :
    ∃ f : Test (ℝ × (Fin n → ℝ) × (Fin (n+1) → ℝ)), ∀ s : ℝ,
      (∫ y, f.reject y ∂(gaussianReal s 1).prod ((gaussian 0).prod (gaussian m))) =
      ∫ y, ψ.reject y ∂columnsLaw (s • u) m := by
  obtain ⟨F, hF⟩ := build_column u hu
  let G : ℝ × (Fin n → ℝ) × (Fin (n+1) → ℝ) → Columns (n+1) :=
    Prod.map F id ∘ MeasurableEquiv.prodAssoc.symm
  have hG (s : ℝ) : MeasurePreserving G
      ((gaussianReal s 1).prod ((gaussian 0).prod (gaussian m))) (columnsLaw (s • u) m) :=
    ((hF s).prod (MeasurePreserving.id _)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _))
  refine ⟨⟨ψ.reject ∘ G, ψ.measurable.comp (hG 0).measurable, fun y => ψ.bounds (G y)⟩,
    fun s => ?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map (hG s).measurable.aemeasurable ψ.measurable.aestronglyMeasurable, (hG s).map_eq]

/-- `prop:firstorder`, `sec:firstproof`. A common level restriction at a single
nuisance mean bounds the sum of both errors, including the coincident pair at zero.
The test need neither be invariant nor similar. -/
theorem paired_columns_nonneg (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ψ : Test (Columns (n+1))) (m : Fin (n+1) → ℝ)
    (hs : (∫ y, ψ.reject y ∂columnsLaw 0 m) ≤ α)
    {a : ℝ} (ha : 0 ≤ a) (u : Fin (n+1) → ℝ) (hu : colSq u = 1) :
    2 * miss (zStar hα) a ≤
      (1 - ∫ y, ψ.reject y ∂columnsLaw (a • u) m) +
      (1 - ∫ y, ψ.reject y ∂columnsLaw ((-a) • u) m) := by
  have he := Oracle.oracle_power u hu (zStar hα) 0 m
  rw [zero_smul, Oracle.oracle_size hα u hu m] at he
  rcases ha.eq_or_lt with ha | ha
  · subst a
    rw [neg_zero, zero_smul]
    linarith
  obtain ⟨f, hf⟩ := lift_test u hu m ψ
  rw [← hf a, ← hf (-a)]
  apply paired_miss _ (zStar_spec hα).1.le ha f.measurable f.bounds
  rw [hf 0, zero_smul, ← he]
  exact hs

/-- `prop:firstorder`. Every level-`α` test of both Gaussian columns satisfies
the paired lower bound at opposite shifts and a common first-stage direction. -/
theorem paired_columns (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ψ : Test (Columns (n+2))) (hs : ∀ m, (∫ y, ψ.reject y ∂columnsLaw 0 m) ≤ α)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    2 * miss (zStar hα) a ≤
      (1 - ∫ y, ψ.reject y ∂columnsLaw (a • u) (b • u)) +
      (1 - ∫ y, ψ.reject y ∂columnsLaw ((-a) • u) (b • u)) :=
  paired_columns_nonneg (n+1) hα ψ (b • u) (hs _) ha.le u hu

end CLRT.FirstOrder
