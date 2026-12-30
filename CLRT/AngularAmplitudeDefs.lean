module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Angular amplitude in the finite-part transform of `lem:angular`. -/

@[expose] public section
noncomputable section

namespace CLRT.Kummer

/-- `lem:angular`. The analytic factor in the angular weight before
the finite-part power is attached. -/
def amplitude (s : ℂ) (w : ℕ → ℂ) (x : ℂ) :=
  (1-x)^(-s-1/2) * ∑' m : ℕ, w m * (x/(1-x))^m

end CLRT.Kummer
