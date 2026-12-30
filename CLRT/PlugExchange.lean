module

public import CLRT.PlugExchangePatch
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


theorem Patch.augment_integrable (h : Patch n m hγ P d c) {F : Mat → ℝ}
    (hi : Integrable F (betaLaw (n+2) m)) :
    Integrable (fun K => augment (n+2) m P c d K * F K) (betaLaw (n+2) m) := by
  refine hi.bdd_mul (c := 1) (augment_measurable (n+2) m P c d).aestronglyMeasurable
    (ae_of_all _ fun K => ?_)
  rw [norm_eq_abs,abs_of_nonneg (h.augment_bounds K).1]
  exact (h.augment_bounds K).2

theorem Patch.augment_integral (hm : 2 ≤ m) (h : Patch n m hγ P d c) {F : Mat → ℝ}
    (hi : Integrable F (betaLaw (n+2) m)) :
    (∫ K, augment (n+2) m P c d K * F K ∂betaLaw (n+2) m) =
      c * ∫ s, ((∫ E, F (P.plus (hPlus P.r s)+E) ∂noise d) +
          (∫ E, F (P.plus (hMinus P.r s)+E) ∂noise d))/2 ∂refLaw N := by
  let _ := beta_probability (show 2 ≤ n+2 by omega) hm
  have hb : Integrable (Function.uncurry (fun K s => addPair (n+2) m P c d K s * F K))
      ((betaLaw (n+2) m).prod (refLaw N)) := by
    refine (hi.comp_fst (refLaw N)).bdd_mul (c := 1)
      (addPair_measurable (n+2) m P c d).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (refLaw_support N)] with p hp
    have hx := h.addPair_bounds p.1 hp
    rw [norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  simp only [augment,← integral_mul_const]
  rw [integral_integral_swap hb,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [refLaw_support N] with s hs
  exact paired_integral (h.covPlus (P.h_mem hs).1) (h.covPlus (P.h_mem hs).2) h.mass hi

theorem flagExchange_integral (hm : 2 ≤ m) (h : Patch n m hγ P d c)
    {F : Mat → ℝ} (hi : Integrable F (betaLaw (n+2) m)) :
    (∫ K, ((flagExchange h).reject K - (matrixRule (n+1) m hγ).reject K) * F K
      ∂betaLaw (n+2) m) = c * shiftDiff P d F := by
  simp only [flagExchange,add_sub_cancel_left,sub_mul,reduceMass]
  rw [integral_sub (h.augment_integrable hi)
    (paired_integrable (h.covMinus true) (h.covMinus false) h.mass hi),
    h.augment_integral hm hi,paired_integral (h.covMinus true) (h.covMinus false) h.mass hi,
    shiftDiff,mul_sub]

theorem exchange {n m : ℕ} {γ d c : ℝ} {hγ : γ ∈ Ioo (0:ℝ) 1} {P : Pair (n+2+m)}
    (hm : 2 ≤ m) (h : Patch n m hγ P d c) :
    ∃ τ : Test Mat, ∀ F : Mat → ℝ, Continuous F → Integrable F (betaLaw (n+2) m) →
      (∫ K, (τ.reject K - (matrixRule (n+1) m hγ).reject K) * F K ∂betaLaw (n+2) m) =
        c * shiftDiff P d F :=
  ⟨flagExchange h,fun _ _ hi => flagExchange_integral hm h hi⟩

end CLRT.Plug

