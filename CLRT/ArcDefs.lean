module

public import CLRT.InversionRaw
public import CLRT.RateComparison

/-! Inversion of an arbitrary common test, and the comparison class in `cor:setsrate`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

/-- The same nonrandomized, invariant, sign symmetric improvement is
used at every candidate. No restriction to a particular statistic is made. -/
structure Rule (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (τ : Test (Columns (n+2))) : Prop where
  binary : τ.Binary
  feasible : Rates.feasible C n hα τ
  invariant : Rates.invariant τ
  signs : ∀ S T, τ.reject (-S,T) = τ.reject (S,T) ∧ τ.reject (S,-T) = τ.reject (S,T)

theorem Rule.of_data {τ : Test Data} (hb : τ.Binary) (hf : Rates.feasible C n hα
    (asTest τ (n+2))) : Rule C n hα (asTest τ (n+2)) :=
  ⟨fun x => hb (statistic x),hf,invariant_data _,separate_signs _⟩

theorem known_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : (knownRule n hα).Binary :=
  clrt_binary (knownCritical_measurable n hα)

theorem self (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Rule C n hα (clrtLevel n hα).1 :=
  Rule.of_data (known_binary n hα) (feasible_self C n hα)

/-- Joint membership of the observation and the accepted candidate. -/
def invert (τ : Test (Columns k)) (p : ℝ → ℝ × ℝ) : Set (Columns k × ℝ) :=
  {x | τ.reject (oriented (p x.2) x.1) = 0}

theorem invert_data (τ : Test Data) (p : ℝ → ℝ × ℝ) :
    invert (asTest τ k) p = confidence τ p := rfl

theorem measurable_invert (τ : Test (Columns k)) (hp : Continuous p) :
    MeasurableSet (invert τ p) := by
  have hc : Continuous (fun z : Columns k × ℝ => oriented (p z.2) z.1) := by
    unfold oriented mixColumns fitColumn
    fun_prop
  exact measurableSet_eq_fun (τ.measurable.comp hc.measurable) measurable_const

/-- Expected arc length in radians. -/
def expected (τ : Test (Columns k)) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) :=
  length (Inversion.signalLaw R u v) arc (invert τ circular)

/-- Expected arc length removed, net of the expected length added. -/
def reduction (φ ψ : Test (Columns k)) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) :=
  expected φ R u v - expected ψ R u v

/-- Expected arc length of the symmetric difference. -/
def changed (φ ψ : Test (Columns k)) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) :=
  length (Inversion.signalLaw R u v) arc (symmDiff (invert ψ circular) (invert φ circular))

/-- The two suprema in `cor:setsrate`. -/
def best (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (obj : Test (Columns (n+2)) → Test (Columns (n+2)) → ℝ → (Fin (n+2) → ℝ) → ℝ × ℝ → ℝ)
    (R : ℝ) (u : Fin (n+2) → ℝ) (v : ℝ × ℝ) :=
  sSup {x : ℝ | ∃ τ, Rule C n hα τ ∧ x = obj (clrtLevel n hα).1 τ R u v}

end CLRT.Arc
