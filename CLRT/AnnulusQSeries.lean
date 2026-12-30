module

public import CLRT.AnnulusExpandTaylor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite scalar series in reciprocal signal strength in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

/-- `sec:rapid`, F.3. A scalar series in the reciprocal squared radius. -/
def ScalarSeries (J : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, b 0 = c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
    |f q - ∑ j ∈ range (J+1), (1/q)^j * b j| ≤ C*(1/q)^(J+1)

end CLRT.Annulus
