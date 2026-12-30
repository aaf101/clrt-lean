module

public import CLRT.PlugScatterDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reference coordinate and conditional exchange in `sec:plugangle`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

def refLaw : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => (directions (n+1)).map (fun v => (v 0)^2)

instance (N : ℕ) : IsProbabilityMeasure (refLaw N) := by
  cases N with
  | zero => rw [refLaw]; infer_instance
  | succ n =>
    rw [refLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply 0).pow_const (2:ℕ)).aemeasurable).mpr inferInstance

def angularDiff (N : ℕ) (r a b : ℝ) (F : ℝ → ℝ → ℝ) (q : Mat) :=
  let x := a*√q.1 + b*q.2.1
  let y := b*√q.2.2
  let d := x^2+y^2
  (∫ s, Estimated.angularAverage (F d) r s ∂refLaw N) -
    Estimated.angularAverage (F d) r (x^2/d)

theorem refLaw_support (N : ℕ) : ∀ᵐ s ∂refLaw N, s ∈ Icc (0:ℝ) 1 := by
  cases N with
  | zero => simp [refLaw]
  | succ n =>
    have hm : Measurable (fun v : Fin (n+1) → ℝ => (v 0)^2) := by fun_prop
    rw [refLaw,ae_map_iff (p := fun s => s ∈ Icc (0:ℝ) 1) hm.aemeasurable
      measurableSet_Icc]
    filter_upwards [directions_unit (0 : Fin (n+1))] with v hv
    exact ⟨sq_nonneg _, (Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)).trans_eq hv⟩

end CLRT.Plug
