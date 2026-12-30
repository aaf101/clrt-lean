module

public import CLRT.Tight

@[expose] public section
noncomputable section
open MeasureTheory

namespace CLRT

/-- The transform T₀ of `lem:exact` on the closed quadrant. The two
coordinates of the spherical variable are indexed from zero in Lean. -/
def Tzero (n : ℕ) (P : ProbabilityMeasure Scale.Quadrant) (c X : ℝ) :=
  ∫ x, (∫ u, (u 0)^2 * Real.cos ((x.2:ℝ) * Real.sqrt c * u 0) *
      Real.exp (Real.sqrt ((x.1:ℝ)^2 + (x.2:ℝ)^2) * Real.sqrt X * u 1)
      ∂directions (n+2)) ∂(P : Measure Scale.Quadrant)

end CLRT
