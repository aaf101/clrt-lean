module

public import CLRT.ReserveStrips
public import CLRT.ReserveLikelihoodDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A binary test with matched strip probabilities for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve
open Oracle

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {α ε L q δ c C B : ℝ}

private theorem known_reject (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (t z d : ℝ) (ht : 0 < t) :
    (knownRule n hα).reject ((t^2,z),d) =
      if Y n α t d < z^2/t^2 then 1 else 0 := by
  let c := knownCritical n α (t^2)
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα _
  have hq : 0 < t^2 := by positivity
  change (if c < lrStatistic (d + z^2/t^2) (t^2) z then (1:ℝ) else 0) = _
  apply if_congr _ rfl rfl
  rw [← not_le,lr_le_iff _ _ _ _ hc,acceptance_iff _ _ _ _ (z^2/t^2) d hq hc rfl
    (add_sub_cancel_right d (z^2/t^2)).symm,← le_sub_iff_add_le,div_le_iff₀ hc,
    mul_comm _ c,not_le]
  rfl

private theorem binary_point (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hL : 2 ≤ L)
    (p : Data) :
    let r := (knownRule n hα).reject p +
      change n α ε L (Real.sqrt p.1.1) (p.1.2^2/p.1.1,p.2)
    r = 0 ∨ r = 1 := by
  rcases p with ⟨⟨q,z⟩,d⟩
  dsimp only [change]
  split
  · rename_i ht
    have ht' : 0 < Real.sqrt q := by linarith
    have ht₄ : 4 ≤ (Real.sqrt q)^2 := by nlinarith
    have hq := (Real.sqrt_pos.mp ht').le
    have he := known_reject n hα (Real.sqrt q) z d ht'
    rw [Real.sq_sqrt hq] at he
    rw [he]
    by_cases ha : (z^2/q,d) ∈ added n α ε (Real.sqrt q)
    · obtain ⟨_,_,hc,_,h⟩ := Swap.uniform_boundary n hα
      have hY : 0 ≤ Y n α (Real.sqrt q) d :=
        hc.le.trans (h _ ht₄ _ (added_d ha)).1
      have hy := added_le ha hY
      have hn : (z^2/q,d) ∉ removed n α ε (Real.sqrt q) := fun hr => hy.not_gt (removed_gt hr)
      simp [ha,hn,hy.not_gt]
    by_cases hr : (z^2/q,d) ∈ removed n α ε (Real.sqrt q)
    · simp [ha,hr,removed_gt hr]
    simp [ha,hr]
    exact le_or_gt _ _
  · rw [add_zero]
    exact clrt_binary (knownCritical_measurable n hα) _


/-- A nonrandomized implementation of the slope improvement in
`sec:invariant`, using two separated residual intervals. -/
def rule (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hL : 2 ≤ L) : Test Data where
  reject p := (knownRule n hα).reject p +
    change n α ε L (Real.sqrt p.1.1) (p.1.2^2/p.1.1,p.2)
  measurable := (knownRule n hα).measurable.add
    ((change_measurable n hα ε L).comp
      (show Measurable (fun p : Data => (Real.sqrt p.1.1,p.1.2^2/p.1.1,p.2)) by fun_prop))
  bounds p := by
    rcases binary_point n hα ε hL p with h|h
    · rw [h]; exact ⟨le_rfl,zero_le_one⟩
    · rw [h]; exact ⟨zero_le_one,le_rfl⟩

theorem rule_binary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hL : 2 ≤ L) :
    (rule n hα ε hL).Binary := binary_point n hα ε hL

theorem rule_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ε : ℝ) (hL : 2 ≤ L)
    (S T : Fin (n+2) → ℝ) (hq : 0 < colSq T) :
    (asTest (rule n hα ε hL) _).reject (S,T) -
      (asTest (knownRule n hα) _).reject (S,T) =
        change n α ε L (Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S) := by
  have he : colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [asTest,rule,Function.comp_apply,statistic,sq_abs,add_sub_cancel_left]
  rw [perp,he,div_pow,Real.sq_sqrt hq.le]

theorem rule_similar (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hL : 2 ≤ L)
    (hm : ∀ t ≥ L, Matched n α ε c C B t) :
    CondSimilar α (asTest (rule n hα ε hL) (n+2)) := by
  refine conditional_transfer (change_measurable n hα ε L)
    (rule_eq n hα ε hL) ?_ (known_clrt_condSimilar n hα)
  intro t
  by_cases ht : L ≤ t
  · have ha := measurable_added n hα ε t
    have hr := measurable_removed n hα ε t
    obtain ⟨h₁,h₂⟩ := (hm t ht).masses hα
    simp only [change,ite_eq_left ht]
    have hi : Integrable (1 : ℝ × ℝ → ℝ) (ydLaw n) := integrable_const _
    rw [integral_sub (hi.indicator ha) (hi.indicator hr),
      integral_indicator_one ha,integral_indicator_one hr,h₁,h₂,sub_self]
  · simp [change,ht]

end CLRT.Reserve
