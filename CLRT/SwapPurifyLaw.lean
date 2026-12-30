module

public import CLRT.SwapPurifySection
public import CLRT.Rates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT.Swap
open Conditional (gaussian)

private theorem conditional_formula (n : ℕ) (ψ : Test Data)
    (t : Fin (n+2) → ℝ) (hq : 0 < colSq t) :
    conditionalRejection (asTest ψ (n+2)) t =
      ∫ x, (∫ d, ψ.reject ((colSq t,|x*Real.sqrt (colSq t)|),d) ∂chiSqLaw (n+1))
        ∂gaussianReal 0 1 := by
  let f := fun s => statistic (s,t)
  let g := fun p : ℝ × ℝ => ((colSq t,|p.1*Real.sqrt (colSq t)|),p.2)
  let ν := (gaussianReal 0 1).prod (chiSqLaw (n+1))
  have hf : Measurable f := statistic_measurable.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := by unfold g; fun_prop
  have he : (gaussian 0).map f = ν.map g := by
    ext A hA
    rw [Measure.map_apply hf hA,Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
    exact statistic_slice t hq hA
  have hi : Integrable (ψ.reject ∘ g) ν :=
    (ψ.integrable (ν.map g)).comp_measurable hg
  change (∫ s, ψ.reject (f s) ∂gaussian 0) = _
  rw [← integral_map hf.aemeasurable ψ.measurable.aestronglyMeasurable,he,
    integral_map hg.aemeasurable ψ.measurable.aestronglyMeasurable]
  exact integral_prod _ hi

private theorem conditional_eq (n : ℕ) (ψ χ : Test Data)
    (he : ∀ y, (∫ d, χ.reject (y,d) ∂chiSqLaw (n+1)) =
      ∫ d, ψ.reject (y,d) ∂chiSqLaw (n+1))
    (m : Fin (n+2) → ℝ) :
    conditionalRejection (asTest χ (n+2)) =ᵐ[gaussian m]
      conditionalRejection (asTest ψ (n+2)) := by
  filter_upwards [(Conditional.gaussian_ac m 0).ae_le (norm_positive_ae 0)] with t ht
  rw [conditional_formula n χ t ht,conditional_formula n ψ t ht]
  exact integral_congr_ae (ae_of_all _ fun _ => he _)

/-- `sec:logproof`. Equality of rejection mass at each pair of statistics
preserves size conditional on the entire second column. -/
theorem split_condSimilar (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) :
    CondSimilar α (asTest (splitReorder n ψ (knownRule n hα)) (n+2)) :=
  fun m => (conditional_eq n ψ _ (split_mass n hα ψ) m).trans (hs m)

private def gapTest (ψ φ : Test Data) : Test Data where
  reject p := |ψ.reject p - φ.reject p|
  measurable := continuous_abs.measurable.comp (ψ.measurable.sub φ.measurable)
  bounds p := ⟨abs_nonneg _,abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (φ.bounds p).1).trans (ψ.bounds p).2,
      (sub_le_self _ (ψ.bounds p).1).trans (φ.bounds p).2⟩⟩

private theorem gap_integral {k : ℕ} (ψ φ : Test Data) (m : Fin k → ℝ) :
    Rates.disagreement (columnsLaw 0 m) (asTest ψ k) (asTest φ k) =
      ∫ t, conditionalRejection (asTest (gapTest ψ φ) k) t ∂gaussian m :=
  integral_prod_symm _ ((asTest (gapTest ψ φ) k).integrable ((gaussian 0).prod (gaussian m)))

/-- `sec:logproof`. The decision change probability relative to the CLRT
is unchanged at every null mean. -/
theorem split_null_disagreement (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data)
    (m : Fin (n+2) → ℝ) :
    let φ := knownRule n hα
    let χ := splitReorder n ψ φ
    Rates.disagreement (columnsLaw 0 m) (asTest χ (n+2)) (asTest φ (n+2)) =
      Rates.disagreement (columnsLaw 0 m) (asTest ψ (n+2)) (asTest φ (n+2)) := by
  intro φ χ
  rw [gap_integral,gap_integral]
  exact integral_congr_ae
    (conditional_eq n (gapTest ψ φ) (gapTest χ φ) (split_disagreement n hα ψ) m)

end CLRT.Swap
