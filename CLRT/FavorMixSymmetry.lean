module

public import CLRT.FavorMixDiscussion
public import CLRT.ReserveRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The loss from imposing rotation invariance in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n : ℕ} {α K : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ρ : Test (Columns (n+2))}

private theorem lower_uniform (n : ℕ) {R : ℝ} (hr : 2 ≤ R) :
    1/R^3 ≤ lowerRate n R := by
  have hp : 0 < R := by linarith
  have hlog := log_pos (by linarith : 1 < R)
  rcases n with _|_|n
  · exact le_rfl
  · rw [lowerRate]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hp]) (sq_nonneg _)
  · rw [lowerRate]
    exact one_div_le_one_div_of_le (by positivity) (by rw [pow_succ]; nlinarith [sq_nonneg R])


/-- Discussion of `thm:rates`. Every witness attaining the unrestricted
rate along its preferred axis must give up rotation invariance. -/
theorem DirectionalWitness.not_invariant (h : DirectionalWitness n hα ρ) (C : Coordinates) :
    ¬ invariant ρ := by
  intro hin
  obtain ⟨K,hK,hi⟩ := (Fisher.invariant_bound n hα).I_upper
  obtain ⟨_,_,h₀⟩ := h.bounds
  obtain ⟨c,hc,hg⟩ := h₀ 1 one_ne_zero
  obtain ⟨R,hr,hl,hu⟩ := (hg.and ((eventually_ge_atTop (2:ℝ)).and
    (eventually_gt_atTop (K/c)))).exists
  have hp : 0 < R := by linarith
  have he : (1:ℝ)^2+√(R^2-1^2)^2 = R^2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have ha := ((mul_le_mul_of_nonneg_left (lower_uniform n hl) hc.le).trans (hr C).1).trans
    ((le_I (h.feasible C) hin he (Outer.axis_unit n)).trans (hi C R (by linarith)))
  field_simp at ha hu
  linarith

end CLRT.Favor
