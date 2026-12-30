module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The phase and kernel in `eq:ABC`. -/

@[expose] public section
noncomputable section
namespace CLRT.ABC

/-- The two real phases correspond to x and −x. -/
def phase (q y d v x : ℝ) :=
  ((1-v)*q+v*(y+d))/2 + x*Real.sqrt (v*(1-v)*q*y)

/-- The Gaussian average at a single lag and angular argument. -/
def J (l : ℂ) (q y d v : ℝ) :=
  Complex.exp (l*↑(((1-v)*q+v*(y+d))/2)) * Complex.cosh (l*↑(Real.sqrt (v*(1-v)*q*y)))

/-- Average of the two signs at an intermediate argument. -/
def symmPhase (l : ℂ) (q y d v x : ℝ) :=
  (Complex.exp (l*↑(phase q y d v x)) + Complex.exp (l*↑(phase q y d v (-x))))/2

/-- Derivative in the parallel coordinate y, extended continuously to zero. -/
def slope (l : ℂ) (q y d v : ℝ) :=
  (v:ℂ)/2 * (l * J l q y d v + (1-(v:ℂ))*q*l^2 *
    ∫ x in (0:ℝ)..1, symmPhase l q y d v x)

end CLRT.ABC
