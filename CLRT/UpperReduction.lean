module

public import CLRT.AngularMoment
public import CLRT.RateOrder
public import CLRT.SwapLower
public import CLRT.UpperDisagreement
public import CLRT.UpperProfile
public import CLRT.UpperStrip
public import CLRT.UpperUniform

/-! Conditional reduction of `thm:log` to the two integrability claims in
`sec:logproof`. Neither of these claims is established here. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Upper
open Rates FirstOrder

/-- `thm:log`, `eq:logpower` and `eq:uniformsharp`, conditional on the individual
gain and loss moments. The bounds for the single witness hold jointly over
alternatives and the null disagreement limit permits varying directions. -/
theorem theorem_two_of_moments (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    (ha : AngularMixture.AngularIntegrable C n hα)
    (hb : ∀ ψ, Rates.feasible C n hα ψ → ∀ l ∈ Ioo (1:ℝ) 2,
      Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    Tendsto (fun R => Real.log (G C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (I C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (A C n hα w R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (D C n hα R) / R^2) atTop (𝓝 (-(1/6))) ∧
    UniformUpper C n hα ∧
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      (∀ C, Rates.feasible C n hα (asTest ψ (n+2))) ∧ invariant (asTest ψ (n+2)) ∧
      (∀ S T, (asTest ψ (n+2)).reject (-S,T) = (asTest ψ (n+2)).reject (S,T) ∧
              (asTest ψ (n+2)).reject (S,-T) = (asTest ψ (n+2)).reject (S,T)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1) ∧
      ∀ u : ℝ → Fin (n+2) → ℝ, (∀ R, colSq (u R) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2)
          atTop (𝓝 (-(1/6))) := by
  have hu := (ratio_uniform C n hα ha.ratio_integrable).uniform
  have hd := (loss_uniform C n hα hb).weighted.D_upper
  obtain ⟨hG,hI,hA⟩ := limits_of_upper C n hα ht hn hi hu
  obtain ⟨ψ,δ,hψ,hf,hrot,hsg,hg,hl⟩ := Swap.common_lower n hα ht.le
  exact ⟨hG,hI,hA,hl.D_log (hf C) hd,hu,ψ,δ,hψ,hf,hrot,hsg,hg,
    hl.null_log_path (hf C) hd⟩

end CLRT.Upper
