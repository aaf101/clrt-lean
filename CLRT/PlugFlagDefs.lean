module

public import CLRT.PlugCongruence
public import CLRT.PlugScatterDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

def flag (j : Fin k) (a b : ℝ) (q K : Mat) :=
  sphereF j (quad K (a*√q.1+b*q.2.1) (b*√q.2.2))

theorem flag_measurable (j : Fin k) (a b : ℝ) :
    Measurable (Function.uncurry (flag j a b)) := by
  unfold Function.uncurry flag quad
  apply (sphereF_measurable j).comp
  fun_prop

theorem quad_transport (x z y a b : ℝ) (K : Mat) :
    quad (transport x z y K) a b = quad K (a*x+b*z) (b*y) := by
  unfold quad transport
  ring

theorem flag_eval (j : Fin k) (a b : ℝ) (p : Columns k × Columns m)
    (hr : scatter p.2 ∈ pd) :
    flag j a b (factor (scatter p.1 + scatter p.2)) (gram p) =
      sphereF j (colSq (fitColumn p.1.1 p.1.2 a b)) := by
  rw [flag,←quad_transport,←quad_scatter]
  change sphereF j (quad (expand _ (gram p)) a b) = _
  rw [gram,expand_project (total_pd _ hr)]

end CLRT.Plug
