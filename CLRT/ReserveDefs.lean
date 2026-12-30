module

public import CLRT.SphericalSeries
public import CLRT.Independence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional likelihood for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

/-- The conditional squared projection and residual at a nonzero T. -/
def ydLaw (n : ℕ) := (chiSqLaw 1).prod (chiSqLaw (n+1))

instance (n : ℕ) : IsProbabilityMeasure (ydLaw n) := by
  unfold ydLaw
  infer_instance

/-- The sign-averaged conditional likelihood numerator at r = bt.
The Gaussian and marginal factors are kept outside the y,d integral. -/
def K (n : ℕ) (a r y d : ℝ) :=
  (sphereF (0:Fin (n+2)) ((r+a*Real.sqrt y)^2+a^2*d) +
    sphereF (0:Fin (n+2)) ((r-a*Real.sqrt y)^2+a^2*d))/2

theorem K_measurable (n : ℕ) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => K n a p.1 p.2.1 p.2.2) := by
  have hf := sphereF_measurable (0:Fin (n+2))
  unfold K
  fun_prop

end CLRT.Reserve
