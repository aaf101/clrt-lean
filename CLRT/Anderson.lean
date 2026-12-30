module

public import CLRT.AndersonSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict disagreement with the angular Bayes rule in `sec:fixedR`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Anderson
open Real Conditional

variable {n k : ℕ} {x q z c s t R α : ℝ}

theorem score_cont (j : Fin k) (R : ℝ) : Continuous (score j R) := by
  have hg : Continuous (fun y : Columns k => (colSq y.1,colSq y.2,colDot y.1 y.2)) := by
    unfold colSq colDot; fun_prop
  exact (ratio_cont j R).comp hg

/-- The test compares the null-to-alternative ratio with the prior odds,
with unrestricted randomization at equality, `sec:fixedR`. -/
def OddsRule (j : Fin k) (R t : ℝ) (ψ : Test (Columns k)) : Prop :=
  ∀ y, (score j R y < t → ψ.reject y = 1) ∧ (t < score j R y → ψ.reject y = 0)

def bayes (j : Fin k) (R t : ℝ) : Test (Columns k) where
  reject y := if score j R y < t then 1 else 0
  measurable := Measurable.ite (isOpen_lt (score_cont j R) continuous_const).measurableSet
    measurable_const measurable_const
  bounds _ := by split <;> simp

theorem bayes_odds (j : Fin k) (R t : ℝ) : OddsRule j R t (bayes j R t) :=
  fun _ => ⟨fun h => ite_eq_left h,fun h => ite_eq_right h.not_gt⟩


private theorem off_cutoff (j : Fin k) (hR : 0 < R) (hc : 0 < c) (hq : 0 < q) (t : ℝ) :
    ∃ s ∈ Ioo 0 q, ratio j R (c+s) q (√(c*(q-s))) ≠ t := by
  obtain ⟨u,hu,hq'⟩ := exists_between hq
  obtain ⟨v,hv,hu'⟩ := exists_between hq'
  have he := (ratio_boundary j hR hc q ⟨hu,hq'⟩ ⟨hu.trans hv,hu'⟩ hv).ne
  by_cases h : ratio j R (c+u) q (√(c*(q-u))) = t
  · exact ⟨v,⟨hu.trans hv,hu'⟩,fun hh => he (hh.trans h.symm)⟩
  exact ⟨u,⟨hu,hq'⟩,h⟩

/-- For the angular prior of `sec:fixedR`, every odds rule disagrees with
the CLRT at each nonzero T on a set of positive conditional probability.
Randomized decisions at indifference are allowed. -/
theorem conditional_disagreement (hα : α ∈ Ioo (0:ℝ) 1) (j : Fin (n+2))
    (hR : 0 < R) {ψ : Test (Columns (n+2))} (hψ : OddsRule j R t ψ)
    (m T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    0 < gaussian m {S | ψ.reject (S,T) ≠ (asTest (knownRule n hα) (n+2)).reject (S,T)} := by
  let q := colSq T
  let c := knownCritical n α q
  have hc : 0 < c := (Calibration.cutoff_spec (chiCalibration n) hα (le_max_right q 0)).1
  let f := fun p : ℝ × ℝ => ratio j R p.1 q p.2
  have hf : Continuous f := (ratio_cont j R).comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨s,hs,h⟩ := off_cutoff j hR hc hq t
  rcases lt_or_gt_of_ne h with h|h
  · have he : {p | f p < t} ∈ 𝓝 (c+s,√(c*(q-s))) :=
      (isOpen_lt hf continuous_const).mem_nhds h
    refine (boundary_support m T hc hs he).1.trans_le (measure_mono ?_)
    intro S hS
    have hg := (lr_le_iff_det (colSq S) q (colDot S T) c hc).mpr hS.2.le
    change ψ.reject (S,T) ≠ (asTest (knownRule n hα) (n+2)).reject (S,T)
    rw [(hψ (S,T)).1 hS.1,knownRule,clrt_reject]
    exact ne_of_ne_of_eq one_ne_zero (ite_eq_right hg.not_gt).symm
  · have he : {p | t < f p} ∈ 𝓝 (c+s,√(c*(q-s))) :=
      (isOpen_lt continuous_const hf).mem_nhds h
    refine (boundary_support m T hc hs he).2.trans_le (measure_mono ?_)
    intro S hS
    have hg := lt_of_not_ge (mt (lr_le_iff_det (colSq S) q (colDot S T) c hc).mp hS.2.not_ge)
    change ψ.reject (S,T) ≠ (asTest (knownRule n hα) (n+2)).reject (S,T)
    rw [(hψ (S,T)).2 hS.1,knownRule,clrt_reject]
    exact ne_of_ne_of_eq zero_ne_one (ite_eq_left hg).symm


/-- Unconditional version of the `sec:fixedR` comparison, under every pair of means. -/
theorem disagreement (hα : α ∈ Ioo (0:ℝ) 1) (j : Fin (n+2))
    (hR : 0 < R) {ψ : Test (Columns (n+2))} (hψ : OddsRule j R t ψ)
    (m v : Fin (n+2) → ℝ) :
    0 < columnsLaw m v {y | ψ.reject y ≠ (asTest (knownRule n hα) (n+2)).reject y} := by
  refine pos_of_ne_zero fun h => ?_
  have he : ∀ᵐ y ∂columnsLaw m v, ψ.reject y = (asTest (knownRule n hα) (n+2)).reject y :=
    ae_iff.mpr h
  have hs : MeasurePreserving Prod.swap (columnsLaw v m) (columnsLaw m v) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hi := Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae he)
  obtain ⟨T,ht,hT⟩ := (hi.and ((gaussian_ac v 0).ae_le (norm_positive_ae 0))).exists
  exact (conditional_disagreement hα j hR hψ m T hT).ne' (ae_iff.mp ht)

end CLRT.Anderson

