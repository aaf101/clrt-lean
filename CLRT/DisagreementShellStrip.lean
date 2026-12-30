module

public import CLRT.SmallAngleSum
public import CLRT.ABCMoments
public import CLRT.UpperUniformLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The acceptance strip and its complement in the proof of J.7. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Upper
open Rates FirstOrder
variable {C : Coordinates} {n : ℕ} {α j w l : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- The accepted part of the absolute-width strip. -/
def acceptedStrip (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (j w : ℝ) : Set (Columns (n+2)) :=
  {p ∈ shell (n+2) j | (clrtLevel n hα).1.reject p = 0 ∧ |offset n α p| ≤ w}

/-- The complement within the same shell. Additional rejection is already zero
on the CLRT rejection region, so no acceptance restriction is needed. -/
def beyondStrip (n : ℕ) (α j w : ℝ) : Set (Columns (n+2)) :=
  {p ∈ shell (n+2) j | w < |offset n α p|}

theorem accepted_strip_upper (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hj : 0 ≤ j) (hw : 0 < w) :
    (columnsLaw 0 0).real (acceptedStrip n hα j w) ≤
      stripConstant n hα * Real.exp (1/2) * (1+j)^(n+2) * Real.exp (-j/2) * w := by
  refine le_trans (measureReal_mono ?_) (strip_shell n hα hj hw)
  intro p hp
  let τ : Test (Columns (n+2)) :=
    ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have h : 0 < positive n hα τ p := by simp [positive,τ,hp.2.1]
  exact ⟨hp.1,offset_nonneg n hα τ p h,(le_abs_self _).trans hp.2.2⟩

private theorem beyond_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (j w : ℝ) :
    MeasurableSet (beyondStrip n α j w) := by
  have hm : Measurable (fun p => |offset n α p|) := by
    simp_rw [← Real.norm_eq_abs]
    exact (offset_measurable n hα).norm
  exact (shell_meas _ j).inter (measurableSet_lt measurable_const hm)

theorem beyond_strip_upper (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hl : 0 < l) (j : ℝ) (hw : 0 < w) (hi : Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    (∫ p in beyondStrip n α j w, positive n hα ψ p ∂columnsLaw 0 0) ≤
      (Real.exp (-(l*j/2))/w) * (∫ p, loss n hα ψ l p ∂columnsLaw 0 0) := by
  let m := Real.exp (-(l*j/2))/w
  have hn (p) : 0 ≤ m * loss n hα ψ l p := by
    have := (positive_mem n hα ψ p).1
    unfold m loss
    positivity
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := beyondStrip n α j w)
    (hi.const_mul m) (ae_of_all _ hn))
  refine setIntegral_mono_on (positive_int _ _ _ _).integrableOn (hi.const_mul m).integrableOn
    (beyond_meas n hα j w) ?_
  intro p hp
  have h := Real.exp_le_exp.mpr (show l*j/2 ≤ l*colSq p.2/2 by
    linarith [mul_le_mul_of_nonneg_left hp.1.1 hl.le])
  have h' := mul_le_mul hp.2.le h (Real.exp_pos _).le (abs_nonneg _)
  have hg := mul_le_mul_of_nonneg_left h' (positive_mem n hα ψ p).1
  unfold m loss
  rw [Real.exp_neg]
  field_simp
  linarith only [hg]


private theorem shell_decompose (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (j w : ℝ) :
    (∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0) ≤
      (columnsLaw 0 0).real (acceptedStrip n hα j w) +
      ∫ p in beyondStrip n α j w, positive n hα ψ p ∂columnsLaw 0 0 := by
  have hm : MeasurableSet (acceptedStrip n hα j w) := by
    have hu : Measurable (fun p => |offset n α p|) := by
      simp_rw [← Real.norm_eq_abs]
      exact (offset_measurable n hα).norm
    exact (shell_meas _ _).inter (((clrtLevel n hα).1.measurable (measurableSet_singleton 0)).inter
      (measurableSet_le hu measurable_const))
  let μ := columnsLaw (0:Fin (n+2) → ℝ) 0
  have hi := positive_int n hα ψ μ
  have hi' : Integrable ((acceptedStrip n hα j w).indicator 1) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).indicator hm
  have hi'' := hi.indicator (beyond_meas n hα j w)
  rw [← integral_indicator (shell_meas _ _),← integral_indicator_one hm,
    ←integral_indicator (beyond_meas _ hα _ _),←integral_add hi' hi'']
  apply integral_mono (hi.indicator (shell_meas _ _)) (hi'.add hi'')
  intro p
  rw [Pi.add_apply]
  have hn := positive_mem n hα ψ p
  have h₁ : 0 ≤ (acceptedStrip n hα j w).indicator (fun _ => (1:ℝ)) p :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have h₂ : 0 ≤ (beyondStrip n α j w).indicator (positive n hα ψ) p :=
    indicator_nonneg (fun _ _ => (positive_mem n hα ψ _).1) _
  by_cases hp : p ∈ shell (n+2) j
  · rw [indicator_of_mem hp]
    by_cases hb : w < |offset n α p|
    · rw [indicator_of_mem (show p ∈ beyondStrip n α j w from ⟨hp,hb⟩)]
      exact le_add_of_nonneg_left h₁
    have hm' : (clrtLevel n hα).1.Binary :=
      fun x => clrt_binary (knownCritical_measurable n hα) (statistic x)
    rcases hm' p with ha|hr
    · rw [indicator_of_mem (show p ∈ acceptedStrip n hα j w from ⟨hp,ha,le_of_not_gt hb⟩)]
      exact hn.2.trans (le_add_of_nonneg_right h₂)
    exact (show positive n hα ψ p = 0 by
      rw [positive,hr,max_eq_right (sub_nonpos.mpr (ψ.bounds p).2)]).trans_le
        (add_nonneg h₁ h₂)
  rw [indicator_of_notMem hp]
  exact add_nonneg h₁ h₂


/-- The strip width balancing the two contributions in J.7. -/
def balancingWidth (l j : ℝ) : ℝ := Real.exp (-(l-1)*j/4)

theorem width_small (hα : α ∈ Ioo (0:ℝ) 1) (hl : 1 < l) :
    ∀ᶠ j : ℝ in atTop, balancingWidth l j ∈ Ioo (0:ℝ) ((zStar hα)^2/4) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < (l-1)/4 by linarith))
  have hp := (zStar_spec hα).1
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (zStar hα)^2/4 by positivity))] with j hj
  refine ⟨Real.exp_pos _,?_⟩
  change Real.exp (-((l-1)/4*j)) < _ at hj
  rw [balancingWidth,show -(l-1)*j/4 = -((l-1)/4*j) by ring]
  exact hj

/-- J.7. The uniform central moment, the outside-strip estimate for arbitrary
width, and the resulting shell bound for the balanced width. -/
theorem central_shell (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (hl : l ∈ Ioo (1:ℝ) 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ ψ, feasible C n hα ψ →
      (∫ p, loss n hα ψ l p ∂columnsLaw 0 0) ≤ B ∧
      (∀ j w : ℝ, 0 < w →
        (∫ p in beyondStrip n α j w, positive n hα ψ p ∂columnsLaw 0 0) ≤
          B * Real.exp (-(l*j/2))/w) ∧
      ∀ j : ℝ, 0 ≤ j →
        (∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0) ≤
          (stripConstant n hα * Real.exp (1/2)+B) * (1+j)^(n+2) *
          Real.exp (-(1+l)*j/4) := by
  obtain ⟨B,hB,h⟩ := loss_uniform C n hα (ABC.moments C n hα ha).2 l hl
  refine ⟨B,hB,?_⟩
  intro ψ hf
  obtain ⟨hi,he⟩ := h ψ hf
  have hb (j w : ℝ) (hw : 0<w) :
      (∫ p in beyondStrip n α j w, positive n hα ψ p ∂columnsLaw 0 0) ≤
        B * Real.exp (-(l*j/2))/w := by
    apply (beyond_strip_upper n hα ψ (zero_lt_one.trans hl.1) j hw hi).trans
    rw [mul_div_assoc B,mul_comm B]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine ⟨he,hb,?_⟩
  intro j hj
  have hp : 0 < balancingWidth l j := Real.exp_pos _
  refine (shell_decompose n hα ψ j (balancingWidth l j)).trans
    ((add_le_add (accepted_strip_upper n hα hj hp) (hb j _ hp)).trans ?_)
  rw [balancingWidth,mul_assoc _ (Real.exp (-j/2)) (Real.exp _),←Real.exp_add,
    mul_div_assoc B,←Real.exp_sub,show -j/2 + -(l-1)*j/4 = -(1+l)*j/4 by ring,
    show -(l*j/2) - -(l-1)*j/4 = -(1+l)*j/4 by ring,add_mul,add_mul]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le
    (one_le_pow₀ (by linarith))) (Real.exp_pos _).le

end CLRT.Upper
