import CLRT

/-!
# Applying the article and the supplement together

The public library supplies every declaration below. The examples depend on the
library in one direction only. Run with `lake env lean -DwarningAsError=true Checks/Submission.lean`.
-/

open MeasureTheory Set Filter Topology CLRT CLRT.Submission

section JointWitness

open CLRT.Inversion CLRT.Rates CLRT.FirstOrder

/-- Theorem S.1 supplies a single rule. For this very rule the null disagreement
has its stated rate, yet either confidence set can have shorter realized arc
length (discussion of Corollary 2). There is no reselection at a new signal. -/
example (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α < alphaZero)
    {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      (∀ u : ℝ → Fin (n+2) → ℝ, (∀ R, colSq (u R) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2)
          atTop (𝓝 (-(1/6)))) ∧
      ∀ (R : ℝ) (u : Fin (n+2) → ℝ) (v : ℝ × ℝ), colSq u = 1 → v.1^2 + v.2^2 = 1 →
        let P := Inversion.signalLaw R u v
        let L := fun (χ : Test Data) (D : Columns (n+2)) =>
          arc.real (candidates (confidence χ circular) D)
        0 < P.real {D | L ψ D < L (knownRule n hα) D} ∧
        0 < P.real {D | L (knownRule n hα) D < L ψ D} := by
  obtain ⟨_,_,_,_,_,ψ,δ,hψ,_,_,_,_,hD⟩ := Supplement.theorem_s1 C n hα ht hn hi
  exact ⟨ψ,δ,hψ,hD,(realized_lengths n hα hψ).2⟩

end JointWitness

-- Article. Keep the two numbering systems accessible from the same import.
#check CLRT.Raw.theorem_one
#check CLRT.PlugRaw.theorem_four
#check CLRT.Submission.theorem_one
#check CLRT.Submission.theorem_one_improvement
#check CLRT.Submission.corollary_one
#check CLRT.Submission.corollary_two
#check CLRT.Submission.proposition_one_fixed
#check CLRT.Submission.proposition_one_on_sample
#check CLRT.Submission.corollary_three
#check CLRT.Submission.lemma_one
#check CLRT.Submission.lemma_two
#check CLRT.Submission.theorem_two
#check CLRT.Submission.theorem_two_improvement
#check CLRT.Submission.recalibrated_improvement
#check CLRT.Submission.identified_gain_infimum_on_sample

-- Supplemental appendix.
#check CLRT.Upper.theorem_two
#check CLRT.Submission.Supplement.proposition_s1
#check CLRT.Submission.Supplement.chj_finite
#check CLRT.Submission.Supplement.corollary_s1_pointwise
#check CLRT.Submission.Supplement.corollary_s1_wap
#check CLRT.Submission.Supplement.theorem_s1
#check CLRT.Submission.Supplement.lemma_s1
#check CLRT.Submission.Supplement.lemma_s2
#check CLRT.Submission.Supplement.lemma_s2_density
#check CLRT.Submission.Supplement.lemma_s2_geometric
#check CLRT.Submission.Supplement.lemma_s3
#check CLRT.Submission.Supplement.lemma_s4
#check CLRT.Submission.Supplement.tail_margins
#check CLRT.Submission.Supplement.continuation
#check CLRT.Submission.Supplement.uniform_abc
#check CLRT.Submission.Supplement.proposition_s2
#check CLRT.Submission.Supplement.corollary_s2_interval
#check CLRT.Submission.Supplement.corollary_s2_circle
#check CLRT.Submission.Supplement.corollary_s2_rates
#check CLRT.Submission.Supplement.corollary_s2_clrt
