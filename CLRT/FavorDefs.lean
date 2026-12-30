module

public import CLRT.PolarGaussian
public import CLRT.OracleAngularLimitDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Scalar coordinates for a test favoring the first axis, `sec:angular`.
The ambient dimension is n+2, so each tangent space has dimension n+1. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor

def axis (n : ℕ) : Fin (n+2) → ℝ := Pi.single 0 1

def field (n : ℕ) (g : ℝ → ℝ) (v : Fin (n+2) → ℝ) :=
  g (v 0) • (axis n - v 0 • v)

def negDiv (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ((n:ℝ)+1)*x*g x - (1-x^2)*deriv g x

def slope (n : ℕ) (a d r x : ℝ) :=
  a * Real.sqrt d * Real.sinh (a*r*x) *
    (sphereF (0:Fin (n+3)) (a^2*d*(1-x^2)) / ((n:ℝ)+1))

def primitive (n : ℕ) (a B d r x : ℝ) :=
  ∫ v in (0:ℝ)..x, Real.exp (B*v) * slope n a d r v

end CLRT.Favor
