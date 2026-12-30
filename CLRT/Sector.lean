module

public import CLRT.ArcModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# The two endpoint terms in Appendix B.1

Evaluate `eq:continuation-sectors` on upper semicircles in c. Here R is
the square root of the radius, u is the angular displacement from iR²,
and k = n+2. The frequency grid makes the second term real at u = 0.
-/

@[expose] public section
noncomputable section

open Real
namespace CLRT.Sector

def radius (n j : ℕ) : ℝ := √(4*π*j + π*((n:ℝ)+4)/2)

def point (R u : ℝ) : ℂ :=
  R * Complex.exp (((π:ℂ)/4 + u/2) * Complex.I)

def amp (n : ℕ) (R u : ℝ) : ℝ :=
  √(2/π) * Real.exp (R^2 * Real.sin u/2) / R^(n+2)

def phase (n : ℕ) (R u : ℝ) : ℝ :=
  R^2 * (1-Real.cos u)/2 - ((n:ℝ)+2)*u/2

def rotate (n : ℕ) (R u : ℝ) : ℂ :=
  Complex.exp ((-(phase n R (max u 0) : ℂ) / ((n:ℂ)+1)) * Complex.I)

def wave (n : ℕ) (R u : ℝ) : ℂ :=
  amp n R u * Complex.exp ((phase n R u : ℂ) * Complex.I)

/-- The endpoint term λ in `eq:continuation-sectors` at z = √c. -/
def lambda (n : ℕ) (z : ℂ) :=
  (√(2/π) : ℝ) * Complex.exp (((π:ℂ)*((n:ℂ)+3)/2)*Complex.I) *
    Complex.exp (-(z^2)/2) / z^(n+2)

end CLRT.Sector
