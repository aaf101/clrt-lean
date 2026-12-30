module

public import CLRT.Main

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT

/-- `cor:small`. The same rule improves everywhere while disagreeing
with the CLRT with uniformly small probability. -/
theorem small_disagreement (n : ℕ) {α ε : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ ψ : Test Data, ∃ δ : ℝ,
      Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      sSup {p : ℝ | ∃ (a b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 ∧
        (columnsLaw (a • u) (b • u)).real
          {x | (asTest ψ (n+2)).reject x ≠ (asTest (knownRule n hα) (n+2)).reject x} = p} < ε := by
  apply uniformly_rare_disagreement _ hε
  intro ξ hξ
  obtain ⟨ψ,δ,imp,_⟩ := known_improvement n hα ξ hξ
  exact ⟨ψ,δ,imp⟩

/-- `cor:infinity`. The test, its gain constant and its distinctness are
fixed before any weighting of the alternatives. -/
theorem failure_at_infinity (n : ℕ) {α ξ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      let φ := asTest (knownRule n hα) (n+2)
      let χ := asTest ψ (n+2)
      (0 < ∫ p, φ.reject p * (1 - χ.reject p) ∂columnsLaw 0 0) ∧
      ∀ W : Measure (Signal (n+2)), IsProbabilityMeasure W →
        wap W signalLaw φ ≤ wap W signalLaw χ ∧
        (wap W signalLaw φ < wap W signalLaw χ ↔ 0 < W {θ | θ.1 ≠ 0}) ∧
        ∀ R : ℝ, (∀ᵐ θ ∂W, θ.1 ^ 2 + θ.2.1 ^ 2 = R ^ 2) → 0 < W {θ | θ.1 ≠ 0} →
          0 < δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ∧
          δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ≤
            wap W signalLaw χ - wap W signalLaw φ := by
  obtain ⟨ψ,δ,h,_⟩ := known_improvement n hα ξ hξ
  have hs := known_clrt_condSimilar n hα
  refine ⟨ψ,δ,h,h.distinct hs (clrt_binary (knownCritical_measurable n hα)) 0,?_⟩
  intro W hW
  exact ⟨(h.weighted hs W).1,(h.weighted hs W).2,fun _ hr hw => h.sphere hs _ hr hw⟩

end CLRT
