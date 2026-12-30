module

public import CLRT.FavorMixSymmetry
public import CLRT.FavorDirectional

/-! The gains above the critical significance level. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open FirstOrder Rates

/-- `sec:angular`. The fixed directional test after radial purification.
The preferred-direction conclusion includes all four sign pairs. -/
theorem pure_directional (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : alphaZero < α) : ∃ τ, DirectionalWitness n hα τ := by
  obtain ⟨_,_,h⟩ := directional n hα
  exact h.witness ht


/-- `thm:rates` (ii). `High.RatesAt.pointwise` and
`High.RatesAt.average` give the invariant and weighted optima,
with a common nonrandomized test. The separate directional test
attains the lower column for G in every dimension. -/
theorem theorem_three_ii (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : alphaZero < α) :
    (∃ ψ d, High.RatesAt n hα ψ d) ∧
    ∃ τ, DirectionalWitness n hα τ ∧ (∀ C, feasible C n hα τ) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, a ≠ 0 → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ R : ℝ in atTop, ∀ C : Coordinates,
          let b := Real.sqrt (R^2-a^2)
          let g := gain (columnsLaw (a • axis n) (b • axis n)) τ (clrtLevel n hα).1
          c * lowerRate n R ≤ g ∧ g ≤ G C n hα R ∧ G C n hα R ≤ M * upperRate n R := by
  obtain ⟨τ,h⟩ := pure_directional n hα ht
  exact ⟨High.invariant_rates n hα ht,τ,h,h.feasible,h.bounds⟩

end CLRT.Favor
