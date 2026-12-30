module

public import CLRT.SwapPurify

/-!
# Agreement on rank-deficient data after rearrangement

For at least two instruments the set of pairs with a zero lower
eigenvalue has probability zero under every mean. On this set the
binary improvement can be chosen to coincide with the CLRT.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace CLRT.Swap

private def reset (φ ψ : Test Data) : Test Data where
  reject p := if p ∈ agreement 0 then φ.reject p else ψ.reject p
  measurable := Measurable.ite (agreement_measurable le_rfl) φ.measurable ψ.measurable
  bounds p := by split <;> first | exact φ.bounds p | exact ψ.bounds p

private theorem off_agreement (n : ℕ) :
    ∀ᵐ p ∂centralData (n+2), p ∉ agreement 0 := by
  have hq : ∀ᵐ p ∂centralData (n+2), 0 < p.1.1 := by
    have hm : MeasurableSet {p : Data | 0 < p.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    rw [centralData,ae_map_iff statistic_measurable.aemeasurable hm]
    exact Measure.quasiMeasurePreserving_snd.ae (norm_positive_ae 0)
  have hd : ∀ᵐ p ∂centralData (n+2), 0 < p.2 := by
    rw [centralData_factor]
    exact Measure.quasiMeasurePreserving_snd.ae (residual_pos n)
  filter_upwards [hq,hd] with p hq' hd'
  rw [agreement_iff le_rfl,not_not]
  exact ⟨hq',by simpa [endpoint] using hd'⟩

private theorem reset_ae (n : ℕ) (φ ψ : Test Data) (s t : Fin (n+2) → ℝ) :
    (asTest (reset φ ψ) (n+2)).reject =ᵐ[columnsLaw s t] (asTest ψ (n+2)).reject := by
  have h0 : columnsLaw s t ≪ columnsLaw 0 0 :=
    (Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)
  apply h0.ae_le
  have he := off_agreement n
  rw [centralData,ae_map_iff statistic_measurable.aemeasurable
    (agreement_measurable le_rfl).compl] at he
  filter_upwards [he] with y hy
  exact ite_eq_right hy

private theorem reset_similar {n : ℕ} {α : ℝ} (φ ψ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) :
    CondSimilar α (asTest (reset φ ψ) (n+2)) := by
  have h : (reset φ ψ).reject =ᵐ[centralData (n+2)] ψ.reject := by
    filter_upwards [off_agreement n] with p hp
    exact ite_eq_right hp
  apply calibrated_condSimilar (Nat.succ_pos _) _ (D := ∅) (φ := ψ.reject)
  exact ⟨(reset φ ψ).measurable,(reset φ ψ).bounds,eqOn_empty _ _,
    fun s hs' => (integral_congr_ae (ae_restrict_of_ae h)).trans
      ((calibrated_of_condSimilar hs ∅).2.2.2 s hs')⟩

/-- `thm:log`, `sec:logproof`. Enforce agreement at zero without changing
the power or null disagreement of the rearranged test. -/
theorem purify_agreement (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) :
    ∃ χ : Test Data, χ.Binary ∧ EqOn χ.reject (knownRule n hα).reject (agreement 0) ∧
      CondSimilar α (asTest χ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → meanPower ψ a b u ≤ meanPower χ a b u) ∧
      ∀ m, Rates.disagreement (columnsLaw 0 m) (asTest χ (n+2)) (asTest (knownRule n hα) (n+2)) =
        Rates.disagreement (columnsLaw 0 m) (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨σ,hb,hs',hp,hd⟩ := purify_disagreement n hα ψ hs
  let φ := knownRule n hα
  refine ⟨reset φ σ,?_,fun _ hx => ite_eq_left hx,reset_similar φ σ hs',?_,?_⟩
  · intro p
    by_cases h : p ∈ agreement 0
    · simpa only [reset, h, ↓reduceIte] using
        (show φ.reject p = 0 ∨ φ.reject p = 1 from clrt_binary (knownCritical_measurable n hα) p)
    · simpa only [reset, h, ↓reduceIte] using hb p
  · intro a b u hu
    exact (hp a b u hu).trans_eq (integral_congr_ae (reset_ae n φ σ (a • u) (b • u))).symm
  · intro m
    refine Eq.trans ?_ (hd m)
    apply integral_congr_ae
    filter_upwards [reset_ae n φ σ 0 m] with y hy
    rw [hy]

end CLRT.Swap
