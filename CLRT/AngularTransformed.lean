module

public import CLRT.AngularDensity
public import CLRT.AngularFinite

/-! The angular transform with endpoint at the real part of the moving scale. -/

@[expose] public section
noncomputable section
namespace CLRT.Kummer

/-- `lem:flat`. Finite-part angular integral after deforming to the real segment. -/
def transformed (s l c : ℂ) (w : ℕ → ℂ) (v U : ℝ) :=
  finitePart s (v*l.re) (fun x => Complex.exp (-(U:ℂ)/2*x) * density s l c w x)

end CLRT.Kummer
