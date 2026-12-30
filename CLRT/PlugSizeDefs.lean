module

public import CLRT.FirstLimitCritical
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The residual whitening map and F tails in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

/-- Residual regression coefficient of the second column on the first. -/
def coef (r : Columns m) := colDot r.1 r.2 / colSq r.1

def resid (r : Columns m) := r.2 - coef r • r.1

def firstSD (r : Columns m) := √(colSq r.1 / m)

def secondSD (r : Columns m) := √(colSq (resid r) / m)

/-- Apply the inverse of the positive-diagonal upper triangular
Cholesky factor of the estimated residual covariance. -/
def plugin (p : Columns k × Columns m) : Columns k :=
  ((firstSD p.2)⁻¹ • p.1.1, (secondSD p.2)⁻¹ • (p.1.2 - coef p.2 • p.1.1))

theorem plugin_measurable (k m : ℕ) : Measurable (plugin (k:=k) (m:=m)) := by
  unfold plugin firstSD secondSD resid coef colSq colDot
  fun_prop

/-- The Fisher–Snedecor upper tail defined by independent chi-squares. -/
def Ftail (k m : ℕ) (x : ℝ) :=
  ((chiSqLaw k).prod (chiSqLaw m)).real {p | x < (p.1/k)/(p.2/m)}

/-- Null rejection probability at a fixed standardized second-column mean. -/
def rejection (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) :=
  ∫ p, (asTest (levelRule hγ n) (n+1)).reject (plugin p)
    ∂(columnsLaw 0 v).prod (columnsLaw (0 : Fin m → ℝ) 0)

end CLRT.PlugSize
