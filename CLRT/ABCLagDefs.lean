module

public import CLRT.ABCAmplitudeDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The lag integrals for the two sides of `eq:ABC`. -/

@[expose] public section
noncomputable section
open CLRT.Volterra
namespace CLRT.ABC

/-- The two conditional loss kernels in `sec:logproof`, with i = 1, 2. -/
def Ji (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (z : ℂ) (i : ℕ) (P x : ℝ) :=
  ∫ ξ in (0:ℝ)..D, (ξ:ℂ)^(exponent ν z - 1) * A s w z ξ x * (z-ξ)^i *
    Complex.exp ((z-ξ)*P)

/-- The gain kernel H in `sec:logproof`, with P = Q. -/
def H (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν D : ℝ) (z : ℂ) (k : ℕ) (P x : ℝ) :=
  ∫ ξ in (0:ℝ)..D, (ξ:ℂ)^(exponent ν z - 1) * A s w z ξ x *
    (2 * Real.pi * (z-ξ)) ^ (-((k:ℂ)/2)) * Complex.exp ((1-1/(z-ξ))*P)

end CLRT.ABC
