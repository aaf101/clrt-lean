module

public import CLRT.AnnulusProfileDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Closure properties for the annular corrections in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CLRT.Annulus
variable {f g : ℝ → ℝ}

/-- `sec:rapid`, F.2. Each derivative is a bump times a factor with
at most a finite-order pole at either endpoint. -/
structure RegularBump (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : Function.support f ⊆ Icc (1:ℝ) 2
  ratio (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ x ∈ Ioo (1:ℝ) 2,
    |iteratedDeriv n f x| * ((x-1)*(2-x))^j ≤ K * bump x

theorem RegularBump.value (hf : RegularBump f) :
    ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ x ∈ Ioo (1:ℝ) 2,
      |f x| * ((x-1)*(2-x))^j ≤ K * bump x := by
  simpa using hf.ratio 0

end CLRT.Annulus
