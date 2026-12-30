module

public import CLRT.Experiment

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.CHJ
open Conditional (gaussian)

variable {k : ℕ}

/-- Appendix `sec:chjproof`. Conditional on each fixed second column,
the score gives zero probability to every single value under the null. -/
def Atomless (f : Columns k → ℝ) : Prop :=
  ∀ (t : Fin k → ℝ) (x : ℝ), ∀ᵐ s ∂gaussian 0, f (s,t) ≠ x

/-- Appendix `sec:chjproof`. The lower conditional quantile of the score
at probability 1 − α. This convention also covers gaps in its support. -/
def threshold (f : Columns k → ℝ) (α : ℝ) (t : Fin k → ℝ) :=
  sInf {x : ℝ | (gaussian 0).real {s | x < f (s,t)} ≤ α}

end CLRT.CHJ
