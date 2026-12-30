module

public import CLRT.SwapPurifyLaw

/-!
# Removing randomization while preserving null disagreement

Integrate the two-interval comparison against the likelihood of the
direction and sign mixture. Separate symmetries turn this into power
dominance at each mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Swap
open Conditional (gaussian)

private theorem pair_positive (n : ℕ) :
    ∀ᵐ y ∂projectionPairLaw (n+2), 0 < y.1 := by
  have hm : Measurable (fun p : (Fin (n+2) → ℝ) × ℝ =>
      (colSq p.1,|p.2 * Real.sqrt (colSq p.1)|)) := by
    unfold colSq
    fun_prop
  rw [projectionPairLaw,ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const measurable_fst)]
  exact Measure.quasiMeasurePreserving_fst.ae (norm_positive_ae 0)

private theorem kernel_mono {k : ℕ} (j : Fin k) (i : Alt) (y : ℝ × ℝ) (hy : 0 < y.1) :
    MonotoneOn (fun d => K (sphereF j) i (y,d)) (Ici 0) := by
  intro x hx v hv hxv
  have h := likelihoodDiff_mono (kernel_conditions j).monotone i.a i.b y.2 hy le_rfl hx hv hxv
  unfold likelihoodDiff at h
  exact (sub_le_sub_iff_right _).mp ((div_le_div_iff_of_pos_right (sq_pos_of_pos i.ha)).mp h)

variable {α : ℝ}

private theorem kernel_gain (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (i : Alt) :
    let χ := splitReorder n ψ (knownRule n hα)
    let B := K (sphereF (0 : Fin (n+2))) i
    (∫ p, ψ.reject p * B p ∂centralData (n+2)) ≤
      ∫ p, χ.reject p * B p ∂centralData (n+2) := by
  intro χ B
  have hi : Integrable B (centralData (n+2)) := (kernel_conditions _).shifted i
  rw [centralData_factor] at hi ⊢
  rw [integral_prod _ (ψ.mul_integrable hi),integral_prod _ (χ.mul_integrable hi)]
  apply integral_mono_ae (ψ.mul_integrable hi).integral_prod_left
    (χ.mul_integrable hi).integral_prod_left
  filter_upwards [hi.prod_right_ae,pair_positive n] with y hy hp
  exact split_gain n hα ψ y hy (kernel_mono _ i y hp)

/-- `sec:logproof`. After rearrangement, power weakly increases for both
signs of the shifts and every common direction. -/
theorem split_power (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) (a b : ℝ) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) :
    meanPower ψ a b u ≤ meanPower (splitReorder n ψ (knownRule n hα)) a b u := by
  by_cases ha : a = 0
  · subst a
    rw [meanPower,meanPower,zero_smul,condSimilar_null hs,
      condSimilar_null (split_condSimilar n hα ψ hs)]
  let i : Alt := ⟨|a|,|b|,abs_pos.mpr ha,abs_nonneg b⟩
  let χ := splitReorder n ψ (knownRule n hα)
  have h : meanPower ψ i.a i.b u ≤ meanPower χ i.a i.b u := by
    rw [mixture_power 0 i hu,mixture_power 0 i hu]
    exact mul_le_mul_of_nonneg_left (kernel_gain n hα ψ i) (Real.exp_pos _).le
  simpa only [i,χ,meanPower_abs _ _ _ hu] using h

/-- `thm:log`, final step of `sec:logproof`. One binary replacement
preserves conditional similarity and null disagreement at all means of
the second column, and is at least as powerful at every alternative. -/
theorem purify_disagreement (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) :
    ∃ χ : Test Data, χ.Binary ∧ CondSimilar α (asTest χ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → meanPower ψ a b u ≤ meanPower χ a b u) ∧
      ∀ m, Rates.disagreement (columnsLaw 0 m) (asTest χ (n+2)) (asTest (knownRule n hα) (n+2)) =
        Rates.disagreement (columnsLaw 0 m) (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) :=
  ⟨splitReorder n ψ (knownRule n hα),splitReorder_binary _ _ _,split_condSimilar n hα ψ hs,
    split_power n hα ψ hs,split_null_disagreement n hα ψ⟩

end CLRT.Swap
