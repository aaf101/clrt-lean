module
public import CLRT.FirstLimitBound
public import CLRT.RawSplit
import all CLRT.FirstLimitBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Appendix A.2. The noise norm on the acceptance event. -/
@[expose] public section
noncomputable section
open Set MeasureTheory WithLp
namespace CLRT.FirstOrder
open Conditional (gaussian)

theorem noise_central (k : ℕ) :
    (columnsLaw (k:=k) 0 0).map (fun p => colSq p.1 + colSq p.2) = chiSqLaw (2*k) := by
  have h : MeasurePreserving (Raw.split k k)
      (gaussian (0 : Fin (k+k) → ℝ)) (columnsLaw 0 0) :=
    Raw.split_gaussian _
  rw [two_mul,← h.map_eq,Measure.map_map (by unfold colSq; fun_prop) h.measurable,chiSqLaw]
  congr 1
  funext x
  simp [colSq,Raw.split_apply,Fin.sum_univ_add]

/-- Both columns of the residual noise contribute to the χ² law. -/
theorem noise_law {k : ℕ} (m n : Fin k → ℝ) :
    (columnsLaw m n).map (fun p => colSq (p.1-m) + colSq (p.2-n)) = chiSqLaw (2*k) := by
  have hs (v : Fin k → ℝ) : MeasurePreserving (fun x => v+x) (gaussian 0) (gaussian v) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian v⟩
  have h : MeasurePreserving (fun p => (m+p.1,n+p.2)) (columnsLaw 0 0) (columnsLaw m n) :=
    (hs m).prod (hs n)
  rw [← h.map_eq,Measure.map_map (by unfold colSq; fun_prop) h.measurable]
  simpa [Function.comp_def] using noise_central k

private theorem norm_sub {k : ℕ} (x y : Fin k → ℝ) :
    Real.sqrt (colSq (x-y)) ≤ Real.sqrt (colSq x) + Real.sqrt (colSq y) := by
  have he (w : Fin k → ℝ) : ‖(toLp 2 w : Vec k)‖ = Real.sqrt (colSq w) := by
    rw [EuclideanSpace.norm_eq]
    simp [colSq]
  simpa only [← he,toLp_sub] using norm_sub_le (toLp 2 x : Vec k) (toLp 2 y)

/-- Both displayed inequalities on acceptance in Appendix A.2. -/
theorem noise_bound {n : ℕ} {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u S T : Fin (n+1) → ℝ) (hu : colSq u = 1) (a b : ℝ)
    (h : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ cutoff hα n (colSq T)) :
    let E := colSq (S-a • u) + colSq (T-b • u)
    colSq S ≤ cutoff hα n 0 + E ∧
    |a| ≤ Real.sqrt (cutoff hα n 0) + 2 * Real.sqrt E := by
  intro E
  have hs : colSq S ≤ cutoff hα n 0 + E := by
    have hv := rank_one_noise u (S-a • u) (T-b • u) a b
    simp only [add_sub_cancel,gramMinus] at hv
    have he := h.trans (cutoff_upper n hα _)
    rw [lrStatistic] at he
    unfold E
    linarith only [hv,he]
  have ht : 0 ≤ colSq (T-b • u) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq (x : ℝ) : x ≤ (Real.sqrt x)^2 := by
    rcases le_total x 0 with hx|hx
    · exact hx.trans (sq_nonneg _)
    exact (Real.sq_sqrt hx).symm.le
  have hh (x y : ℝ) : Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), by
      linarith only [hsq x,hsq y,
        mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩
  have hx := (Real.sqrt_le_sqrt hs).trans (hh _ _)
  have hy := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a:=colSq (S-a • u)) ht)
  have hz := norm_sub S (S-a • u)
  rw [sub_sub_cancel,colSq_smul,hu,mul_one,Real.sqrt_sq_eq_abs] at hz
  refine ⟨hs,?_⟩
  unfold E at *
  linarith only [hx,hy,hz]

end CLRT.FirstOrder

