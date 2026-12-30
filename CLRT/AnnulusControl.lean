module
public import CLRT.AnnulusRearrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Nonnegative gains control the integral off the strip (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

variable {U : ℝ} {R : Columns (n+2) → ℝ}

def error (K : Columns (n+2) → ℝ) (α : ℝ) (R : Columns (n+2) → ℝ)
    (p : Columns (n+2)) :=
  |boundaryValue K α (strength p.2) (dStat p) - R p|

structure Component (K : Columns (n+2) → ℝ) (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1)
    (B c U : ℝ) (R : Columns (n+2) → ℝ) (N : ℕ) : Prop where
  symmetry : SymmetricKernel K
  mono : Increasing K
  gap : Slope K c B
  nonneg : 0 ≤ c
  large : 3*B ≤ U
  finite : Integrable (Tail.cost K α) (reference (n+2))
  gain : ∀ ψ, feasible C n hα ψ → NonnegativeGain ψ (clrtLevel n hα).1 (average K)
  inside : IntegrableOn (error K α R) (core (n+2) B U) (reference (n+2))
  small : (∫ p in core (n+2) B U, error K α R p ∂reference (n+2)) ≤ 1/B^N
  outside : (∫ p in (core (n+2) B U)ᶜ, Tail.cost K α p ∂reference (n+2)) ≤ 1/B^N

def control (K : Columns (n+2) → ℝ) (α B U : ℝ) (R : Columns (n+2) → ℝ) :=
  (core (n+2) B U).indicator (error K α R) +
    (core (n+2) B U)ᶜ.indicator (Tail.cost K α)

variable {N : ℕ}

theorem Component.budget (h : Component K C hα B c U R N) :
    Integrable (control K α B U R) (reference (n+2)) ∧
    (∫ p, control K α B U R p ∂reference (n+2)) ≤ 2*(1/B^N) := by
  have hm := core_measurable (n+2) B U
  have hi := h.inside.integrable_indicator hm
  have ho := h.finite.indicator hm.compl
  refine ⟨hi.add ho,?_⟩
  simp only [control,Pi.add_apply]
  rw [integral_add hi ho, integral_indicator hm, integral_indicator hm.compl,two_mul]
  exact add_le_add h.small h.outside

theorem far_inside (hB : 0 < B) (hU : 3*B ≤ U) :
    far n α B w ⊆ core (n+2) B U := by
  intro p hp
  have ht : strength p.2 ∈ Icc (5*B/4) (7*B/4) := hp.1.1
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hp.1.2⟩

theorem Component.estimate (h : Component K C hα B c U R N)
    (hB : 0 < B) (hl : (log B)^2 ≤ B^2/64)
    (ψ : Test (Columns (n+2))) (p : Columns (n+2)) (w : ℝ) :
    delta ψ (clrtLevel n hα).1 p * adjusted K α p +
      penalty n α B w c p * |delta ψ (clrtLevel n hα).1 p| ≤
    control K α B U R p + delta ψ (clrtLevel n hα).1 p * (core (n+2) B U).indicator R p := by
  simp only [control,Pi.add_apply]
  by_cases hp : p ∈ core (n+2) B U
  · rw [indicator_of_mem hp,indicator_of_notMem (notMem_compl_iff.mpr hp),add_zero,
      indicator_of_mem hp]
    obtain ⟨ht,_,hd⟩ := core_bounds hB hl hp
    exact rearrange hα ψ h.symmetry h.mono h.gap h.nonneg ht hd (R p) w
  · have hfar : p ∉ far n α B w := mt (fun hf => far_inside hB h.large hf) hp
    rw [penalty,indicator_of_notMem hfar,zero_mul,add_zero,indicator_of_notMem hp,
      indicator_of_mem (mem_compl hp),zero_add,indicator_of_notMem hp,mul_zero,add_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (delta_le _ _ _)).trans (abs_sub _ _)

theorem far_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (B w : ℝ) :
    MeasurableSet (far n α B w) :=
  ((band_measurable _ _).inter (measurableSet_le
    (show Measurable (fun p : Columns (n+2) => colSq p.1) by unfold colSq; fun_prop)
    measurable_const)).diff (thin_measurable n hα _ _)

theorem delta_int {D : Set (Columns k)} (ψ φ : Test (Columns k))
    (hf : reference k D ≠ ⊤) :
    IntegrableOn (fun p => |delta ψ φ p|) D (reference k) := by
  have : IsFiniteMeasure ((reference k).restrict D) := isFiniteMeasure_restrict.mpr hf
  apply Integrable.abs
  exact Integrable.of_bound (ψ.measurable.sub φ.measurable).aestronglyMeasurable 1
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact delta_le ψ φ p)

/-- Appendix F.4 (`sec:rapid`). The two residual terms cancel before integration. -/
theorem paired_bound {K' : Columns (n+2) → ℝ} {U' : ℝ} {R' : Columns (n+2) → ℝ}
    (h : Component K C hα B c U R N) (h' : Component K' C hα B 0 U' R' N)
    (he : ∀ p, (core (n+2) B U).indicator R p + (core (n+2) B U').indicator R' p = 0)
    (hB : 0 < B) (hl : (log B)^2 ≤ B^2/64)
    (hψ : feasible C n hα ψ) (w : ℝ) :
    c*w*(∫ p in far n α B w, |delta ψ (clrtLevel n hα).1 p| ∂reference (n+2)) ≤ 4*(1/B^N) := by
  let φ := (clrtLevel n hα).1
  have h₁ := center_gain hψ h.symmetry h.finite (h.gain ψ hψ)
  have h₂ := center_gain hψ h'.symmetry h'.finite (h'.gain ψ hψ)
  have hf : IntegrableOn (fun p => |delta ψ φ p|) (far n α B w) (reference (n+2)) :=
    (delta_int ψ φ (band_finite _ B)).mono_set fun _ hp => hp.1.1
  have hm := far_measurable n hα B w
  have hi := (hf.integrable_indicator hm).const_mul (c*w)
  have htotal := integral_mono ((h₁.1.add h₂.1).add hi) (h.budget.1.add h'.budget.1)
  rw [integral_add' (h₁.1.add h₂.1) hi, integral_add' h₁.1 h₂.1,
    integral_add' h.budget.1 h'.budget.1,integral_const_mul,integral_indicator hm] at htotal
  refine le_trans (le_add_of_nonneg_left (add_nonneg h₁.2 h₂.2))
    ((htotal ?_).trans (by linarith only [h.budget.2,h'.budget.2]))
  intro p
  simp only [Pi.add_apply]
  have hh := add_le_add (h.estimate hB hl ψ p w) (h'.estimate hB hl ψ p w)
  have hz : penalty n α B w 0 p = 0 := by simp [penalty]
  rw [hz,zero_mul,add_zero] at hh
  have heq : c*w*(far n α B w).indicator (fun p => |delta ψ φ p|) p =
      penalty n α B w c p * |delta ψ φ p| := by
    by_cases hp : p ∈ far n α B w <;> simp [penalty,hp]
  rw [heq]
  have hzero := congrArg (fun r => delta ψ φ p * r) (he p)
  unfold φ at *
  linarith only [hh,hzero]

end CLRT.Annulus
