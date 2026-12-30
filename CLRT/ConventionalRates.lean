module

public import CLRT.UpperReduction
public import CLRT.SwitchConsequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of the strict conventional regime of `thm:log`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
namespace CLRT.Conventional
open Rates FirstOrder

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- Any strictly negative quadratic log rate implies decay faster than
every inverse power, not only the inverse squared radius. -/
theorem rapid_of_log {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun R : ℝ => Real.log (f R) / R^2) atTop (𝓝 (-c))) (m : ℝ) :
    Tendsto (fun R : ℝ => R^m * f R) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m (c/2) (half_pos hc))
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),hf.eventually
    (eventually_lt_nhds (show -c < -(c/2) by linarith))] with R hR hr
  have hp := zero_lt_one.trans_le hR
  rw [Function.comp_apply,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le m)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp.le m)
  by_cases hz : f R = 0
  · rw [hz,abs_zero]
    positivity
  rw [← Real.exp_log_eq_abs hz]
  exact Real.exp_le_exp.mpr (((div_lt_iff₀ (sq_pos_of_pos hp)).mp hr).le.trans
    (mul_le_mul_of_nonpos_left (by nlinarith) (by linarith)))

/-- `thm:rates` below the threshold. The four suprema all decay faster
than every inverse power of the radius. -/
theorem rapid_of_moments (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    (ha : AngularMixture.AngularIntegrable C n hα)
    (hb : ∀ ψ, feasible C n hα ψ → ∀ l ∈ Ioo (1:ℝ) 2,
      Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0)) (m : ℝ) :
    Tendsto (fun R : ℝ => R^m * G C n hα R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * I C n hα R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * A C n hα w R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R^m * D C n hα R) atTop (𝓝 0) := by
  obtain ⟨hg,hi',ha',hd,_⟩ := Upper.theorem_two_of_moments C n hα ht hn hi ha hb
  exact ⟨rapid_of_log (by norm_num) hg m,rapid_of_log (by norm_num) hi' m,
    rapid_of_log (by norm_num) ha' m,rapid_of_log (by norm_num) hd m⟩

/-- `prop:switch`, including the identified loss in the discussion. The
competing tests and the direction can vary with the radius in the limit. -/
structure SwitchResult (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Prop where
  positive : 0 < Switch.constant n hα
  uniform : ∀ ψ : ℝ → Test (Columns (n+2)), (∀ R, feasible C n hα (ψ R)) →
    ∀ u : ℝ → Fin (n+2) → ℝ, (∀ R, colSq (u R) = 1) →
      Tendsto (fun R => R^2 * disagreement (columnsLaw 0 (R • u R)) (ψ R)
        (Switch.lm (n+2) hα)) atTop (𝓝 (Switch.constant n hα))
  no_switch : ∀ ψ, feasible C n hα ψ → ∀ q₀ : ℝ,
    ¬ ∀ᵐ p ∂columnsLaw 0 0, q₀ < colSq p.2 → ψ.reject p = (Switch.lm (n+2) hα).reject p
  loss : ∀ ψ : Test (Columns (n+2)),
    Level (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) α ψ → ∀ q₀ : ℝ,
    (∀ᵐ p ∂columnsLaw 0 0, q₀ < colSq p.2 → ψ.reject p = (Switch.lm (n+2) hα).reject p) →
      ∃ β π, β ≠ C.β₀ ∧ π ≠ 0 ∧ power (structuralLaw C (n+2)) ψ (β,π) <
        power (structuralLaw C (n+2)) (clrtLevel n hα).1 (β,π)

theorem switch_of_negligible (hd : Tendsto (fun R => R^2 * D C n hα R) atTop (𝓝 0)) :
    SwitchResult C n hα :=
  ⟨Switch.constant_pos n hα,Switch.uniform_of_negligible hd,Switch.no_switch_of_negligible hd,
    Switch.loss_of_switch hd⟩

/-- The conditional loss moments alone imply `prop:switch`. -/
theorem switch_of_moments (hb : ∀ ψ, feasible C n hα ψ → ∀ l ∈ Ioo (1:ℝ) 2,
    Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0)) : SwitchResult C n hα :=
  switch_of_negligible (Upper.loss_uniform C n hα hb).weighted.D_upper.negligible

end CLRT.Conventional
