module

public import CLRT.Inversion
public import CLRT.Small
public import CLRT.Known
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Confidence sets in standardized column coordinates

The candidate direction is expressed in the fixed coordinates of the
observed matrix. The same reduced-data test is used at every candidate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Inversion

variable {k : ℕ}

/-- `cor:inversion`. The pair (D J w, D w) at a unit representative w. -/
def oriented (w : ℝ × ℝ) (D : Columns k) : Columns k :=
  mixColumns (-w.2) w.1 D

/-- `cor:inversion`. The set of accepted lines, represented on the unit circle. -/
def lines (φ : Test Data) (D : Columns k) : Set (ℝ × ℝ) :=
  {w | w.1^2 + w.2^2 = 1 ∧ (asTest φ k).reject (oriented w D) = 0}

/-- `cor:inversion`. The joint acceptance relation in a given parametrization. -/
def confidence (φ : Test Data) (v : ℝ → ℝ × ℝ) : Set (Columns k × ℝ) :=
  {z | (asTest φ k).reject (oriented (v z.2) z.1) = 0}

/-- `sec:setproof`. Inverting the test in any unit parametrization gives
the pullback of the very same set of lines. -/
theorem candidates_eq_lines (φ : Test Data) {v : ℝ → ℝ × ℝ}
    (hv : ∀ t, (v t).1^2 + (v t).2^2 = 1) (D : Columns k) :
    candidates (confidence φ v) D = v ⁻¹' lines φ D := by
  ext t
  exact ⟨fun h => ⟨hv t,h⟩,fun h => h.2⟩

/-- `sec:setproof`. Each acceptance event is jointly Borel in the matrix
and candidate for every continuous direction map. -/
theorem measurable_confidence (φ : Test Data) {v : ℝ → ℝ × ℝ} (hv : Continuous v) :
    MeasurableSet (confidence (k := k) φ v) := by
  have hc : Continuous (fun z : Columns k × ℝ => oriented (v z.2) z.1) := by
    unfold oriented mixColumns fitColumn
    fun_prop
  exact measurableSet_eq_fun ((asTest φ k).measurable.comp hc.measurable) measurable_const

end CLRT.Inversion
