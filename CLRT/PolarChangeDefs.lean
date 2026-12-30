module

public import CLRT.PolarChangeGain
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

/-- `sec:angular`. The directional first-order term conditional on T. -/
def mainTerm (n : ℕ) (α : ℝ) (f : ℝ → ℝ → ℝ) (ε t a : ℝ) (N u : Fin (n+2) → ℝ) :=
  ε/t * colDot (field n (f t) N) u *
    ∫ d in Icc (1:ℝ) 2, slope n a d (sqrt (threshold n α t d)) (colDot N u)
      ∂chiSqLaw (n+1)

/-- `sec:angular`. Conditional approximation on each active shell and
the absolute bound used outside the central range. -/
structure ChangeEstimate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (f : ℝ → ℝ → ℝ) (ε L C : ℝ) : Prop where
  similar : ∀ hf : Measurable (Function.uncurry f), CondSimilar α (dirRule n hα f hf ε L)
  expansion : ∀ t ≥ L, ∀ N u : Fin (n+2) → ℝ, colSq N = 1 → colSq u = 1 → ∀ a ≥ (0:ℝ),
    |exp (a^2/2) * cGain n α f ε L a u (t • N) - mainTerm n α f ε t a N u| ≤
      C * ε^2 / t^2 * colSq (field n (f t) N) * (a * sinh (a * zStar hα)) *
        exp (C * (a * sqrt (1 - colDot N u ^ 2) + a/t))
  crude : ∀ t ≥ L, ∀ N u : Fin (n+2) → ℝ, colSq N = 1 → colSq u = 1 → ∀ a ≥ (0:ℝ),
    |exp (a^2/2) * cGain n α f ε L a u (t • N)| ≤ C * ε * a^2 * exp (C*a)

end CLRT.Favor

