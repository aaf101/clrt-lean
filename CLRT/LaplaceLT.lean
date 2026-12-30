module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The finite-interval Laplace transform used in `lem:cal`. -/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CLRT.Laplace

/-- `lem:cal`. The Laplace transform truncated at d and evaluated at t. -/
def LT (t d : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ r in (0:ℝ)..d, Complex.exp (-(t:ℂ)*r) * f r

end CLRT.Laplace
