module

public import CLRT.Construction
public import CLRT.ScalarCLRT

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT

abbrev Columns (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

variable {k : ℕ}

/-- Statistics of `sec:dual`. Division in ℝ is total, so at q = 0 the
squared projection is zero and d = x, as specified after `eq:boundary`. -/
def statistic (v : Columns k) : Data :=
  ((colSq v.2, |colDot v.1 v.2|),
    colSq v.1 - (colDot v.1 v.2) ^ 2 / colSq v.2)

theorem statistic_measurable : Measurable (statistic (k := k)) := by
  unfold statistic colSq colDot
  fun_prop

def asTest (φ : Test Data) (k : ℕ) : Test (Columns k) :=
  ⟨φ.reject ∘ statistic, φ.measurable.comp statistic_measurable, fun _ => φ.bounds _⟩

/-- `sec:dual`. Each test of the reduced data is invariant to changes
preserving the two lengths and the absolute cross product. -/
theorem asTest_invariant (φ : Test Data) (S T U V : Fin k → ℝ)
    (hx : colSq S = colSq U) (hq : colSq T = colSq V) (hz : |colDot S T| = |colDot U V|) :
    (asTest φ k).reject (S,T) = (asTest φ k).reject (U,V) := by
  have hz' := congrArg (fun x : ℝ => x ^ 2) hz
  simp only [sq_abs] at hz'
  simp only [asTest, Function.comp_apply, statistic, hx, hq, hz, hz']

theorem separate_signs (φ : Test Data) (S T : Fin k → ℝ) :
    (asTest φ k).reject (-S,T) = (asTest φ k).reject (S,T) ∧
    (asTest φ k).reject (S,-T) = (asTest φ k).reject (S,T) := by
  constructor <;> apply asTest_invariant <;> simp [colSq, colDot, Finset.sum_neg_distrib]

theorem simultaneous_rotation (φ : Test Data) (S T : Fin k → ℝ)
    (H : (Fin k → ℝ) → (Fin k → ℝ))
    (hH : ∀ s t, colDot (H s) (H t) = colDot s t) :
    (asTest φ k).reject (H S, H T) = (asTest φ k).reject (S,T) := by
  have he (s : Fin k → ℝ) : colSq (H s) = colSq s := by
    simpa [colSq, colDot, sq] using hH s s
  exact asTest_invariant φ _ _ _ _ (he S) (he T) (congrArg _ (hH S T))

/-- `eq:boundary`. Implement the likelihood comparison using (q, |z|, d). -/
def clrt (c : ℝ → ℝ) (hc : Measurable c) : Test Data where
  reject p := if c p.1.1 < lrStatistic (p.2 + p.1.2 ^ 2 / p.1.1) p.1.1 p.1.2 then 1 else 0
  measurable := by
    refine Measurable.ite (measurableSet_lt (hc.comp (measurable_fst.comp measurable_fst))
      ?_) measurable_const measurable_const
    unfold lrStatistic gramPlus
    fun_prop
  bounds _ := by split <;> simp

theorem clrt_binary {c : ℝ → ℝ} (hc : Measurable c) : (clrt c hc).Binary := by
  intro p
  simp only [clrt]
  split <;> simp

/-- `sec:clrt`. This rule agrees with the LR test on all column pairs. -/
theorem clrt_reject {c : ℝ → ℝ} (hc : Measurable c) (S T : Fin k → ℝ) :
    (asTest (clrt c hc) k).reject (S,T) =
      if c (colSq T) < lrStatistic (colSq S) (colSq T) (colDot S T) then 1 else 0 := by
  simp only [asTest, clrt, Function.comp_apply, statistic, lrStatistic, gramPlus,
    sq_abs, sub_add_cancel]
  rfl

/-- `thm:main`. Agreement on the statistic space gives pointwise agreement
on every pair of columns with sufficiently small residual eigenvalue. -/
theorem agreement_columns {ξ : ℝ} {φ ψ : Test Data}
    (he : EqOn ψ.reject φ.reject (agreement ξ)) (S T : Fin k → ℝ)
    (h : gramMinus (colSq S) (colSq T) (colDot S T) ≤ ξ) :
    (asTest ψ k).reject (S,T) = (asTest φ k).reject (S,T) := by
  apply he (show statistic (S,T) ∈ agreement ξ from ?_)
  simpa [statistic, agreement, gramMinus, gramPlus] using h

end CLRT
