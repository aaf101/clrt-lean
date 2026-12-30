module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section
namespace CLRT.Scale

/-- Rayleigh inequality used for the spectral separation in `eq:profile`.
The exponential weight is the invariant density up to normalization. -/
def gapInequality (M : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  (M-1)*(∫ x in a..b, Real.exp (-(x^2)/2)*(g x)^2) ≤
    ∫ x in a..b, Real.exp (-(x^2)/2)*(deriv g x)^2

end CLRT.Scale

