module
public import CLRT.AnnulusInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Making the residuals cancel in the criterion of Appendix F.4 (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

variable {J N : ℕ} {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {A : ℕ → ℝ → ℝ}
variable {U : ℝ} {W : ℝ → ℝ}

theorem Q_component (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1)
    (hw : RadialWeight W) (hu : 3*B ≤ U)
    (hi : IntegrableOn (fun p => |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p) +
      target n J α B A p|) (core (n+2) B U) (reference (n+2)))
    (hb : (∫ p in core (n+2) B U, |boundaryValue (n:=n) (quadratic W) α (strength p.2) (dStat p) +
      target n J α B A p| ∂reference (n+2)) ≤ 1/B^N)
    (ho : (∫ p in (core (n+2) B U)ᶜ, Tail.cost (quadratic W) α p ∂reference (n+2)) ≤ 1/B^N) :
    Component (quadratic W) C hα B 0 U (-target n J α B A) N := by
  refine ⟨quadratic_symmetric hw.meas,fun t _ hd => monotone_Q hw t hd,?_,le_rfl,hu,
    Tail.cost_integrable (Tail.quadratic_env n hw) hα,
    fun _ hψ => (weighted_comparisons hψ hw hw 0).2,?_,?_,ho⟩
  · intro t _ y r d hy hr hd
    rw [zero_mul]
    exact sub_nonneg.mpr (monotone_Q hw t hd hy (hy.trans hr) hr)
  · unfold error; simpa only [Pi.neg_apply,sub_neg_eq_add] using hi
  · simpa only [error,Pi.neg_apply,sub_neg_eq_add] using hb

theorem no_correction (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1)
    (he : α ≠ alphaZero) (hB : 0 < B) (J N : ℕ) (A : ℕ → ℝ → ℝ) :
    Component (quadratic 0) C hα B 0 (3*B) (-target n J α B A) N := by
  refine Q_component C hα Tail.radial_zero le_rfl ?_ ?_ ?_
  · simp [boundaryValue,reduced,average,quadratic,target,he]
  · simp [boundaryValue,reduced,average,quadratic,target,he]
    positivity
  · simp [Tail.cost,reduced,average,quadratic]
    positivity

def Covered (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :=
  ∀ (J N : ℕ), n + 2 + N ≤ J → ∀ (A : ℕ → ℝ → ℝ), A 0 = bump →
    (∀ i ≤ J, RegularBump (A i)) → ∀ᶠ B : ℝ in atTop, ∃ W U,
    Component (quadratic W) C hα B 0 U (-target n J α B A) N

theorem covered_below (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (he : α ≠ alphaZero) : Covered C n hα := by
  intro J N _ A _ _
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  exact ⟨0,_,no_correction C hα he hB J N A⟩

theorem far_bound (ht : α ≤ alphaZero) (hq : Covered C n hα) (N P : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      (∫ p in far n α B (1/B^P), |delta ψ (clrtLevel n hα).1 p| ∂reference (n+2)) ≤ 1/B^N := by
  let m := P + N + 1
  let J := n+2+m
  obtain ⟨S,f,A,h,hm⟩ := finite_profiles n hα ht (show 2 ≤ J by unfold J; omega)
  obtain ⟨c,hc,hL⟩ := L_component C hα h (N := m) le_rfl hm
  filter_upwards [hL,hq J m le_rfl A h.initial h.residual,small_log,
    eventually_ge_atTop (4/c),eventually_gt_atTop (0:ℝ)] with B h₁ h₂ hl hB hb ψ hψ
  obtain ⟨W,U,h₂⟩ := h₂
  have hbound := paired_bound h₁ h₂ (cancel h hb h₂.large) hb hl hψ (1/B^P)
  apply le_of_mul_le_mul_left (hbound.trans ?_) (by positivity : 0 < c*(1/B^P))
  unfold m
  rw [pow_succ,pow_add]
  field_simp
  linarith [(div_le_iff₀ hc).mp hB]

end CLRT.Annulus
