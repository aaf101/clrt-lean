module

public import CLRT.Tight
public import CLRT.Concentration

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CLRT.Scale

/-- Appendix B.2, `sec:escape`. Weak convergence on the closed quadrant
retains unit mass and admits limits concentrated partly on the axes. -/
def BoundedLimit (τ : ℝ) (μ : ℕ → FinitePrior Alt) : Prop :=
  ∃ (C : ℝ) (P : ProbabilityMeasure Quadrant),
    0 < C ∧ (∀ j, Z τ (μ j) ≤ C) ∧
    Tendsto (prior ∘ μ) atTop (𝓝 P) ∧
    (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C

/-- Appendix B.3, `eq:scale`. The same sequence of scales works for
every fixed tolerance δ. The probability bound is uniform over sets
outside that tolerance. -/
def GrowingScale {k : ℕ} (i : Fin k) (τ : ℝ) (μ : ℕ → FinitePrior Alt) : Prop :=
  Escapes τ μ ∧ ∃ A : ℕ → ℝ, Tendsto A atTop atTop ∧
    (∀ᶠ j in atTop, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ (k+4) ≤
      N i (A j) (μ j)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ S : Finset (μ j).indices,
      (∀ x ∈ S, δ ≤ |radius x / A j - 1/τ|) →
      ∑ x ∈ S, derivativeWeight i (A j) (μ j) x ≤ Real.exp (-(τ*δ^2/4) * A j^2)

theorem subsequence {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (i : Fin k) (μ : ℕ → FinitePrior Alt) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (BoundedLimit τ (μ ∘ j) ∨ GrowingScale i τ (μ ∘ j)) := by
  by_cases he : Escapes τ μ
  · obtain ⟨j, A, hj, hA, hN⟩ := choose_scale i hτ he
    refine ⟨j,hj, Or.inr ⟨fun L => (he L).comp hj.tendsto_atTop, A, hA, hN, ?_⟩⟩
    intro δ hδ
    filter_upwards [hN, hA.eventually (concentration i hτ hδ)] with l hl hc
    exact hc _ hl
  · obtain ⟨C,P,j,hC,hj,hb,hl,hi⟩ := nonescape_limit hτ he
    exact ⟨j,hj,Or.inl ⟨C,P,hC,hb,hl,hi⟩⟩

end CLRT.Scale

namespace CLRT

/-- `lem:positive`. Two remaining exclusions in Appendices B–E.
The first can use weak convergence with a uniform exponential moment.
The second can use the scale and concentration estimates. -/
theorem dual_iff_no_limits (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ξ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    DualBound n hα ξ τ ↔
      (∀ μ, Scale.BoundedLimit τ μ →
        ¬ Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0)) ∧
      (∀ μ, Scale.GrowingScale (0 : Fin (n+2)) τ μ →
        ¬ Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0)) := by
  rw [dual_iff_no_sequence]
  constructor
  · exact fun h => ⟨fun μ _ ht => h ⟨μ,ht⟩, fun μ _ ht => h ⟨μ,ht⟩⟩
  rintro ⟨hb, hg⟩ ⟨μ, hμ⟩
  obtain ⟨j,hj,h⟩ := Scale.subsequence hτ (0 : Fin (n+2)) μ
  exact h.elim (fun l => hb _ l (hμ.comp hj.tendsto_atTop))
    (fun l => hg _ l (hμ.comp hj.tendsto_atTop))

end CLRT
