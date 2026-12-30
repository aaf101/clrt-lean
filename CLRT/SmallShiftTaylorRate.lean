module
public import CLRT.SmallShiftTaylor
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix J.6. Taylor interpolation at small shifts. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped ContDiff
namespace CLRT.Upper.SmallShift


open Rates FirstOrder

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- At fixed b, changing the first shift cannot decrease the signal
length below |b|. This controls H without a change in exponent. -/
theorem height_bound {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ R : ℝ in atTop, G C n hα R ≤ Real.exp (-c*R^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, B ≤ |b| → ∀ ψ, feasible C n hα ψ →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        height (fun x : ℝ => gain (columnsLaw (x • u) (b • u)) ψ (clrtLevel n hα).1) ≤
          Real.exp (-c*b^2) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨max T 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro b hb ψ hψ u hu
  apply height_le
  intro x _
  let r := Real.sqrt (x^2+b^2)
  have hr : x^2+b^2 = r^2 := (Real.sq_sqrt (by positivity)).symm
  have hw : |b| ≤ r := (Real.sqrt_sq_eq_abs b).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x)))
  rw [abs_of_nonneg (feasible_nonneg hψ x b u hu)]
  apply (le_G hψ hr hu).trans
  apply (hT r (((le_max_left _ _).trans hb).trans hw)).trans
  rw [Real.exp_le_exp,← hr]
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (sq_nonneg x)) (neg_nonpos.mpr hc.le)

private theorem choose_order {c d : ℝ} (hd : d<c) :
    ∃ m : ℕ, 2 < m ∧ 0 < (1:ℝ)-2/m ∧ d < c*(1-2/m) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (2*c/(c-d)))
  obtain ⟨hm₂,hl⟩ := max_lt_iff.mp hm
  have hm₀ : 0 < (m:ℝ) := by linarith
  refine ⟨m,by exact_mod_cast hm₂,sub_pos.mpr ((div_lt_one hm₀).mpr hm₂),?_⟩
  have hq : c*(2/m) < c-d := by
    rw [← mul_div_assoc,div_lt_iff₀ hm₀]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hd)).mp hl]
  linarith only [hq]

private theorem absorb {c d : ℝ} (hd : d < c) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, K * Real.exp (-c*R^2) ≤ Real.exp (-d*R^2) := by
  have ht := Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (sub_pos.mpr hd))
  filter_upwards [ht.eventually (eventually_ge_atTop K)] with R hR
  rw [show -d * R^2 = (c-d)*R^2 + -c*R^2 by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le

/-- Letting the Taylor order grow gives the sharp upper rate after
division by a², uniformly even when the nonzero shift tends to zero. -/
theorem normalized (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      G C n hα R ≤ Real.exp (-(1/4-ε)*R^2)) :
    UniformUpper C n hα := by
  intro ε hε
  let δ := min (ε/2) (1/8)
  let c := 1/4-δ
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hc : 0 < c := by unfold c; linarith [show δ ≤ 1/8 from min_le_right _ _]
  have hd : 1/4-ε < c := by unfold c; linarith [show δ ≤ ε/2 from min_le_left _ _]
  obtain ⟨m,hm,hp,hl⟩ := choose_order hd
  let r := (1:ℝ)-2/m
  obtain ⟨K,hK,hg⟩ := gain_estimate m hm
  obtain ⟨B,hB,hh⟩ := height_bound hc (h δ hδ)
  filter_upwards [h ε hε,eventually_ge_atTop (B+1),absorb hl (K/2 * Real.exp (c*r))]
    with R hR hlarge hs
  intro ψ hψ a b u hu _ he
  rcases le_total |a| 1 with ha|ha
  · have h₁ : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
    have hb : B ≤ |b| := by
      by_contra! hx
      have hx' := pow_lt_pow_left₀ hx (abs_nonneg b) (by decide : 2 ≠ 0)
      rw [sq_abs] at hx'
      nlinarith only [hx',h₁,he,hB,pow_le_pow_left₀ (by positivity) hlarge 2]
    obtain ⟨hH,_,_,_,hq⟩ := hg hψ b u hu
    have ht := Real.rpow_le_rpow hH.1 (hh b hb ψ hψ u hu) hp.le
    rw [← Real.exp_mul] at ht
    have he' : -(c*r)*b^2 ≤ c*r + -(c*r)*R^2 := by
      linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hc hp).le,
        congrArg (fun x => (c*r)*x) he]
    have ht' := (Real.exp_le_exp.mpr he')
    rw [Real.exp_add] at ht'
    apply (hq a ha).trans
    rw [mul_comm (b:=a^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ hs
    rw [mul_assoc]
    have hx := ht.trans (le_trans (le_of_eq (by
      rw [show -c*b^2*((1:ℝ)-2/m) = -(c*r)*b^2 by unfold r;ring])) ht')
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx (by positivity))
  · have ht : 1 ≤ a^2 := by simpa using pow_le_pow_left₀ zero_le_one ha 2
    exact (le_G hψ he hu).trans (hR.trans
      (le_mul_of_one_le_left (Real.exp_pos _).le ht))

end CLRT.Upper.SmallShift

