module

public import CLRT.PlugDecision
public import CLRT.PlugCongruence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Invariance of the plug-in test in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Real

open Raw (columnMatrix designEquiv)
open Matrix

variable {k n m N : ℕ} {b c t x y α β₀ γ : ℝ}


theorem base_invar (n : ℕ) (hm : 0 < m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    Invar (baseRule n m hγ) := by
  intro x z y hx hy p hp
  have ht : Plug.scatter (action x z y p).2 ∈ Plug.pd := by
    rw [action,Plug.upper_scatter]
    exact Plug.transport_pd hp hx hy z
  rw [Plug.matrixRule_eq n hγ hm _ ht,Plug.matrixRule_eq n hγ hm p hp,Plug.gram_action hx hy z p hp]

end CLRT.PlugRaw
