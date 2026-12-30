module

public import CLRT.ConventionalRates
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disagreement from a loss moment past one

For `thm:rates` (i) at the critical level, the moment exponent may
initially depend on the competitor. A geometric mixture gives a single
exponent for the whole class.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Critical
open Upper Rates

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- `sec:rapid`. A mixture of competitors failing successively weaker
moments would itself fail every moment with exponent above one. -/
theorem common_loss (h : ∀ ψ, feasible C n hα ψ → ∃ l : ℝ, 1 < l ∧
    Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    ∃ l : ℝ, 1 < l ∧ ∀ ψ, feasible C n hα ψ →
      Integrable (loss n hα ψ l) (columnsLaw 0 0) := by
  by_contra! hu
  let r (j : ℕ) := 1 + 1 / ((j:ℝ) + 1)
  have hp (j) : 1 < r j := lt_add_of_pos_right _ (by positivity)
  choose ψ hf hbad using fun j => hu _ (hp j)
  obtain ⟨l,hl,hi⟩ := h (mix ψ) (mix_feasible ψ hf)
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(l-1))
  have hlt := (div_lt_iff₀ (sub_pos.mpr hl)).mp hj
  have he : 1 / ((j:ℝ)+1) ≤ l-1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hrl : r j ≤ l := by unfold r; linarith only [he]
  have hw : 0 < weight j := by unfold weight; positivity
  have hm : Measurable (loss n hα (ψ j) (r j)) :=
    ((positive_measurable n hα _).mul (show Measurable (fun x => |Upper.offset n α x|) from
      continuous_abs.measurable.comp (offset_measurable n hα))).mul
      (by unfold colSq; fun_prop)
  apply hbad j
  refine (hi.div_const (weight j)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hn : 0 ≤ loss n hα (ψ j) (r j) p :=
    mul_nonneg (mul_nonneg (positive_mem n hα (ψ j) p).1 (abs_nonneg _)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hn,le_div_iff₀' hw]
  simp only [loss,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (positive_component n hα ψ j p) (abs_nonneg _))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrl (by unfold colSq; positivity)) (by norm_num)))
    (Real.exp_pos _).le (mul_nonneg (positive_mem n hα (mix ψ) p).1 (abs_nonneg _))

/-- `sec:rapid`. The common exponent gives a uniform disagreement
bound by splitting off a narrow strip around the rejection boundary. -/
theorem exponential_of_loss (h : ∀ ψ, feasible C n hα ψ → ∃ l : ℝ, 1 < l ∧
    Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ R : ℝ, 0 < R →
      D C n hα R ≤ M * Real.exp (-c * R^2) := by
  obtain ⟨l,hl,hi⟩ := common_loss h
  let γ := (l+3)/4
  have hg : 1 < γ := by unfold γ; linarith
  have hr : 2*γ-l < 1 := by unfold γ; linarith
  have hwi (ψ) (hf : feasible C n hα ψ) :
      Integrable (weighted n hα ψ γ) (columnsLaw 0 0) := by
    have hm : Measurable (weighted n hα ψ γ) :=
      (positive_measurable n hα ψ).mul (by unfold colSq; fun_prop)
    exact ((strip_integrable n hα hr).add (hi ψ hf)).mono' hm.aestronglyMeasurable
      (ae_of_all _ (weighted_le n hα ψ γ l))
  obtain ⟨B,hB,hb⟩ := uniform_integrals (columnsLaw 0 0) (fun ψ => weighted n hα ψ γ)
    hwi (fun ψ _ j p => by
      simp only [weighted,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (positive_component n hα ψ j p) (Real.exp_pos _).le)
  have hpos := zero_lt_one.trans hg
  refine ⟨(1-1/γ)/2,2 * (B * Real.exp (γ*knownCritical n α 0/2)),
    half_pos (sub_pos.mpr ((div_lt_one hpos).mpr hg)),by positivity,?_⟩
  intro R hR
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  obtain ⟨hi',hb'⟩ := hb ψ hw
  apply (disagreement_le_twice hw a b u hu).trans
  rw [mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (shifted_bound hi' hb' hR hpos he u hu) (by norm_num)

/-- The conclusion of `thm:rates` (i), uniform over all radii. -/
theorem rapid_of_loss (h : ∀ ψ, feasible C n hα ψ → ∃ l : ℝ, 1 < l ∧
    Integrable (loss n hα ψ l) (columnsLaw 0 0)) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 0 ≤ R → D C n hα R ≤ B / (1+R)^N := by
  obtain ⟨c,M,hc,hM,hb⟩ := exponential_of_loss h
  refine ⟨max (2^N) (M * ((2/c)^N * N.factorial)),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro R hR
  rw [le_div_iff₀ (by positivity : 0 < (1+R)^N)]
  rcases le_total R 1 with hr|hr
  · apply le_max_of_le_left
    apply (mul_le_mul_of_nonneg_right (D_le_one C n hα R) (by positivity : 0 ≤ (1+R)^N)).trans
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  apply le_max_of_le_right
  have ht : (1+R)^N ≤ (2/c)^N * ((N.factorial:ℝ) * Real.exp (c*R^2)) := calc
    _ ≤ (2/c*(c*R^2))^N := pow_le_pow_left₀ (by positivity)
      (by rw [←mul_assoc,div_mul_cancel₀ _ hc.ne']; nlinarith) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity : 0 < (N.factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp (c*R^2) (by positivity) N)) (by positivity)
  apply (mul_le_mul (hb R (zero_lt_one.trans_le hr)) ht (by positivity) (by positivity)).trans_eq
  rw [neg_mul,Real.exp_neg,← mul_assoc ((2/c)^N),mul_mul_mul_comm,inv_mul_cancel₀
    (Real.exp_pos _).ne',mul_one]

/-- `prop:switch`. Individual loss moments suffice for the uniform
switching comparison and the resulting power loss. -/
theorem switch_of_loss (h : ∀ ψ, feasible C n hα ψ → ∃ l : ℝ, 1 < l ∧
    Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    Conventional.SwitchResult C n hα := by
  obtain ⟨c,M,hc,hM,hb⟩ := exponential_of_loss h
  apply Conventional.switch_of_negligible
  apply exponential_negligible (half_pos hc) (Eventually.of_forall (Swap.D_nonneg C n hα))
  have ht : Tendsto (fun R : ℝ => (c/2)*R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (half_pos hc)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop (Real.log M))]
    with R hR hr
  apply (hb R hR).trans
  rw [← Real.exp_log hM,← Real.exp_add,Real.exp_le_exp]
  linarith only [hr]

end CLRT.Critical
