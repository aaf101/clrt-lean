module
public import CLRT.AnnulusBand
public import CLRT.AnnulusTailDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Conditional similarity and pointwise rearrangement on the annulus. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

def center (K : Columns (n+2) → ℝ) (α : ℝ) (p : Columns (n+2)) :=
  reduced K (strength p.2) (knownCritical n α (colSq p.2)) 0

def adjusted (K : Columns (n+2) → ℝ) (α : ℝ) (p : Columns (n+2)) :=
  average K p - center K α p

theorem average_meas (hm : Measurable K) : Measurable (average K) :=
  (hm.comp (show Measurable (fun p : Columns (n+2) × (Fin (n+2) → ℝ) =>
      (p.1.1,p.1.2+p.2)) by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

theorem center_meas (hm : Measurable K) (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (center K α) := by
  have hh (i : Fin (n+2)) : Measurable (fun t : ℝ => (Pi.single i t : Fin (n+2) → ℝ)) := by
    apply Measurable.of_eval
    intro j
    simp only [Pi.single_apply]
    split <;> fun_prop
  have ht : Measurable (fun p : Columns (n+2) => colSq p.2) := by unfold colSq; fun_prop
  exact (average_meas hm).comp ((((hh 0).comp ((knownCritical_measurable n hα).comp ht).sqrt).add
    measurable_const).prodMk ((hh 0).comp ht.sqrt))

def core (k : ℕ) (B U : ℝ) : Set (Columns k) :=
  {p | strength p.2 ∈ Icc (B/2) U ∧ colSq p.1 ≤ (log B)^2}

def target (n J : ℕ) (α B : ℝ) (A : ℕ → ℝ → ℝ) (p : Columns (n+2)) :=
  if α = alphaZero then dStat p / (strength p.2)^2 * assembled J A B (strength p.2/B) else 0

theorem core_measurable (k : ℕ) (B U : ℝ) : MeasurableSet (core k B U) := by
  have h : Measurable (fun p : Columns k => strength p.2) := by unfold strength colSq; fun_prop
  exact (measurableSet_Icc.preimage h).inter
    (measurableSet_le (show Measurable (fun p : Columns k => colSq p.1) by
      unfold colSq; fun_prop) measurable_const)

private theorem slice_int (ψ : Test (Columns k)) (T : Fin k → ℝ) :
    Integrable (fun S => ψ.reject (S,T)) (gaussian 0) :=
  Integrable.of_bound (ψ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    1 (Eventually.of_forall fun S => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ψ.bounds (S,T)).1]; exact (ψ.bounds _).2)

/-- Appendix F.4 (`sec:rapid`). Subtraction at the axis costs exactly zero
under the product of standard Gaussian and Lebesgue measure. -/
theorem center_gain (hψ : feasible C n hα ψ) (hm : SymmetricKernel K)
    (hi : Integrable (Tail.cost K α) (reference (n+2)))
    (hg : NonnegativeGain ψ (clrtLevel n hα).1 (average K)) :
    NonnegativeGain ψ (clrtLevel n hα).1 (adjusted K α) := by
  let φ := (clrtLevel n hα).1
  have hd : Measurable (delta ψ φ) := ψ.measurable.sub φ.measurable
  have hc : Integrable (fun p => delta ψ φ p * center K α p) (reference (n+2)) := by
    refine hi.mono' (hd.mul (center_meas hm.meas hα)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (delta_le _ _ _)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have he : (∫ p, delta ψ φ p * center K α p ∂reference (n+2)) = 0 := by
    rw [integral_prod_symm _ hc]
    apply integral_eq_zero_of_ae
    filter_upwards [(volume_ac (n+2)).ae_le ((feasible_similar hψ) 0),
      (volume_ac (n+2)).ae_le ((known_clrt_condSimilar n hα) 0)] with T hs ht
    change (∫ S, (ψ.reject (S,T) - φ.reject (S,T)) * center K α (0,T) ∂gaussian 0) = 0
    rw [integral_mul_const,integral_sub (slice_int ψ T) (slice_int φ T)]
    change (conditionalRejection ψ T - conditionalRejection φ T) * _ = 0
    rw [show conditionalRejection ψ T = conditionalRejection φ T from hs.trans ht.symm,
      sub_self,zero_mul]
  simp only [NonnegativeGain,adjusted,mul_sub]
  exact ⟨hg.1.sub hc,by rw [integral_sub hg.1 hc,he,sub_zero]; exact hg.2⟩

end CLRT.Annulus
