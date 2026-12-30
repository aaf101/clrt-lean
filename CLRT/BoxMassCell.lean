module

public import CLRT.Swap

@[expose] public section
noncomputable section
open Set
namespace CLRT.Scale

/-- A rectangle with lower corner (q,a,d) in standardized coordinates.
The second coordinate is the absolute projected component of S. -/
def cell (q a d r : ℝ) : Set Data :=
  {x | x.1.1 ∈ Ioc q (q+r) ∧ x.1.2 / Real.sqrt x.1.1 ∈ Ioc a (a+r) ∧ x.2 ∈ Ioc d (d+r)}

theorem measurableSet_cell (q a d r : ℝ) : MeasurableSet (cell q a d r) := by
  exact ((show Measurable (fun x : Data => x.1.1) by fun_prop) measurableSet_Ioc).inter
    (((show Measurable (fun x : Data => x.1.2 / Real.sqrt x.1.1) by fun_prop)
      measurableSet_Ioc).inter (measurable_snd measurableSet_Ioc))

end CLRT.Scale

