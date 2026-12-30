module

public import CLRT.DirectionDeficitStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.DirectionUpper
open Oracle Conditional FirstOrder

variable {n k : ℕ} {u : Fin k → ℝ} {s b α z : ℝ}

/-- `eq:complex`. Absolute disagreement, weighted by one plus the residual
length, is uniformly of inverse first order in the second mean. -/
theorem weighted_perp (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C ψ, Rates.feasible C n hα ψ →
    ∀ (b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 → 1 ≤ |b| →
    let F := fun p => |ψ.reject p - (clrtLevel n hα).1.reject p| *
      (1+Real.sqrt (perp u p.1))
    Integrable F (columnsLaw 0 (b • u)) ∧ (∫ p, F p ∂columnsLaw 0 (b • u)) ≤ K/|b| := by
  obtain ⟨K,hK,hg⟩ := weighted_deficit n hα
  obtain ⟨J,hJ,hj⟩ := strip_cost_bound n (zStar_spec hα).1
  refine ⟨2*J+4*Real.exp (1/2)*K,by positivity,?_⟩
  intro C ψ hψ b u hu hb F
  have hp := zero_lt_one.trans_le hb
  let φ := (clrtLevel n hα).1
  have hm : Measurable F := by
    have hf := ψ.measurable
    have hh := (clrtLevel n hα).1.measurable
    unfold F perp colSq colDot
    fun_prop
  obtain ⟨hi,hg'⟩ := hg C ψ hψ b u hu hb 1 zero_le_one
  obtain ⟨hi',hj'⟩ := hj u (b • u) hu |b| hp
  have he := (hi'.const_mul (2*|b|)).add (hi.const_mul (4*|b| * Real.exp (1/2)))
  have ht : Integrable F (columnsLaw 0 (b • u)) := he.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun p => by unfold F; positivity)
    (ae_of_all _ (perp_le ψ φ hu hp (zStar hα)))
  refine ⟨ht,(integral_mono ht he (perp_le ψ φ hu hp (zStar hα))).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi'.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hj' (by positivity))
    (mul_le_mul_of_nonneg_left hg' (by positivity))).trans ?_
  rw [← sq_abs b]
  exact le_of_eq (by field_simp)

end CLRT.DirectionUpper
