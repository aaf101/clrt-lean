module
public import CLRT.CHJConvergenceBoundary

/-! The strict likelihood comparison off the null boundary. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.GivenQ

theorem untied (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ p : Columns (n+2) ∂columnsLaw 0 0,
      lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≠
        knownCritical n α (colSq p.2) := by
  filter_upwards [CHJ.limit_no_tie_columns n hα 0 0] with p h
  intro he
  exact h (congrArg Real.sqrt (sub_eq_iff_eq_add.mp he))

end CLRT.GivenQ

