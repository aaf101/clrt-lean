module

public import CLRT.PlugExchangeBump
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.Plug
open Estimated
variable {n k m N : ℕ} {d c γ : ℝ} {A B K : Mat} {hγ : γ ∈ Ioo (0:ℝ) 1} {P : Pair N}


def addPair (k m : ℕ) (P : Pair N) (c d : ℝ) (K : Mat) (s : ℝ) :=
  paired k m c d (P.plus (hPlus P.r s)) (P.plus (hMinus P.r s)) K

def augment (k m : ℕ) (P : Pair N) (c d : ℝ) (K : Mat) :=
  ∫ s, addPair k m P c d K s ∂refLaw N

def reduceMass (k m : ℕ) (P : Pair N) (c d : ℝ) (K : Mat) :=
  paired k m c d (P.minus true) (P.minus false) K

theorem addPair_measurable (k m : ℕ) (P : Pair N) (c d : ℝ) :
    Measurable (Function.uncurry (addPair k m P c d)) := by
  have hp : Continuous P.plus := by unfold Pair.plus Pair.lin; fun_prop
  have ha : Continuous (hPlus P.r) := by unfold hPlus; fun_prop
  have hb : Continuous (hMinus P.r) := by unfold hMinus; fun_prop
  unfold addPair Function.uncurry
  have h := paired_measurable k m c d (a := P.plus ∘ hPlus P.r) (b := P.plus ∘ hMinus P.r)
    (hp.comp ha).measurable (hp.comp hb).measurable
  simpa only [Function.comp_apply] using h

theorem augment_measurable (k m : ℕ) (P : Pair N) (c d : ℝ) :
    Measurable (augment k m P c d) :=
  (addPair_measurable k m P c d).stronglyMeasurable.integral_prod_right'.measurable

theorem reduceMass_measurable (k m : ℕ) (P : Pair N) (c d : ℝ) :
    Measurable (reduceMass k m P c d) := by
  have hm (A : Mat) : Measurable (bump k m c d A) :=
    (bump_measurable k m c d).comp ((measurable_const (a := A)).prodMk measurable_id)
  exact ((hm _).add (hm _)).div_const 2

namespace Patch
variable (h : Patch n m hγ P d c)

include h

theorem covPlus {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Covered (n+2) m c d (P.plus s) :=
  fun E hE => ⟨(h.add s hs E hE).1,(h.add s hs E hE).2.1⟩

theorem covMinus (e : Bool) : Covered (n+2) m c d (P.minus e) :=
  fun E hE => ⟨(h.remove e E hE).1,(h.remove e E hE).2.1⟩

theorem addPair_bounds (K : Mat) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    addPair (n+2) m P c d K s ∈ Icc (0:ℝ) 1 :=
  paired_bounds (h.covPlus (P.h_mem hs).1) (h.covPlus (P.h_mem hs).2) h.mass K

theorem augment_bounds (K : Mat) : augment (n+2) m P c d K ∈ Icc (0:ℝ) 1 := by
  have hb := (refLaw_support N).mono (fun _ hs => h.addPair_bounds K hs)
  have he : Measurable (addPair (n+2) m P c d K) :=
    (addPair_measurable (n+2) m P c d).of_uncurry_left
  have hi : Integrable (addPair (n+2) m P c d K) (refLaw N) :=
    Integrable.of_bound he.aestronglyMeasurable 1
      (hb.mono fun _ hx => by rw [norm_eq_abs,abs_of_nonneg hx.1];exact hx.2)
  exact ⟨integral_nonneg_of_ae (hb.mono fun _ hx => hx.1),
    (integral_mono_ae hi (integrable_const (1:ℝ)) (hb.mono fun _ hx => hx.2)).trans_eq
      (by simp)⟩

theorem reduceMass_bounds (K : Mat) : reduceMass (n+2) m P c d K ∈ Icc (0:ℝ) 1 :=
  paired_bounds (h.covMinus true) (h.covMinus false) h.mass K

theorem augment_zero (hK : 0 < margin (n+1) m hγ K) :
    augment (n+2) m P c d K = 0 := by
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : bump (n+2) m c d (P.plus s) K = 0 := by
    have hn : K-P.plus s ∉ ball d := by
      intro hE
      have hg := (h.add s hs _ hE).2.2
      rw [add_sub_cancel] at hg
      exact hK.not_ge hg.le
    simp [bump,hn]
  apply integral_eq_zero_of_ae
  filter_upwards [refLaw_support N] with s hs
  simp [addPair,paired,he _ (P.h_mem hs).1,he _ (P.h_mem hs).2]

theorem reduceMass_zero (hK : ¬ 0 < margin (n+1) m hγ K) :
    reduceMass (n+2) m P c d K = 0 := by
  have he (e : Bool) : bump (n+2) m c d (P.minus e) K = 0 := by
    have hn : K-P.minus e ∉ ball d := by
      intro hE
      have hg := (h.remove e _ hE).2.2
      rw [add_sub_cancel] at hg
      exact hK hg
    simp [bump,hn]
  simp [reduceMass,paired,he]

end Patch

/-- The randomized exchange of `eq:flagexchange`. The common scalar c
is the moved probability divided by the volume of the noise ball. -/
def flagExchange (h : Patch n m hγ P d c) : Test Mat where
  reject K := (matrixRule (n+1) m hγ).reject K +
    (augment (n+2) m P c d K - reduceMass (n+2) m P c d K)
  measurable := (matrixRule (n+1) m hγ).measurable.add
    ((augment_measurable _ _ _ _ _).sub (reduceMass_measurable _ _ _ _ _))
  bounds K := by
    simp only [matrixRule]
    split
    · next hK =>
      rw [h.augment_zero hK]
      have ⟨hx,hy⟩ := h.reduceMass_bounds K
      constructor <;> linarith
    · next hK =>
      rw [h.reduceMass_zero hK,sub_zero,zero_add]
      exact h.augment_bounds K

end CLRT.Plug

