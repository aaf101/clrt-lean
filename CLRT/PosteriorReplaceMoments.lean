module
public import CLRT.PosteriorReplaceLaw
import all CLRT.PosteriorMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing long chords in the weighted posterior comparison, Appendix G. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u T : Fin k → ℝ} {b t δ : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ]

theorem clip_unit (hn : colSq n = 1) (hu : colSq u = 1) (δ : ℝ) :
    colSq (clip δ n u) = 1 := by unfold clip; split <;> assumption

theorem clip_close (hδ : 0 ≤ δ) (n u : Fin k → ℝ) :
    strength (clip δ n u - n) ≤ δ := by
  unfold clip
  split
  · simp [strength,colSq,hδ]
  exact le_of_not_gt (by assumption)

omit [IsProbabilityMeasure μ] in
theorem clipped_unit (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1) (δ : ℝ) :
    ∀ᵐ u ∂μ.map (clip δ n), colSq u = 1 :=
  (ae_map_iff (clip_meas δ n).aemeasurable (by unfold colSq; measurability)).mpr
    (hu.mono fun _ h => clip_unit hn h δ)

theorem clipped_close (n : Fin k → ℝ) (μ : Measure (Fin k → ℝ)) (hδ : 0 ≤ δ) :
    ∀ᵐ u ∂μ.map (clip δ n), strength (u-n) ≤ δ :=
  (ae_map_iff (clip_meas δ n).aemeasurable
    (measurableSet_le (by unfold strength colSq; fun_prop) measurable_const)).mpr
    (ae_of_all _ fun u => clip_close hδ n u)

theorem second_decreases (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1) (δ : ℝ) :
    second (μ.map (clip δ n)) n ≤ second μ n := by
  rw [second,integral_map (clip_meas δ n).aemeasurable (by unfold chordSq colSq; fun_prop)]
  refine integral_mono_of_nonneg ?_ (chord_int hn hu) ?_
  · exact ae_of_all _ fun _ => by unfold chordSq colSq; positivity
  refine ae_of_all _ fun u => ?_
  simp only [clip]
  split
  · simpa [chordSq,colSq] using (show 0 ≤ colSq (u-n) by unfold colSq; positivity)
  exact le_rfl

private theorem projected (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (he : Plane n e) (δ : ℝ) :
    colDot e (meanDir (μ.map (clip δ n))) ≤
      tang μ n + 2 * ∫ u, out δ n u ∂μ := by
  have ht : colDot e (meanDir μ) ≤ tang μ n := by
    have hl := (le_abs_self _).trans (cs e (tangential n (meanDir μ)))
    rw [unit_strength he.unit,one_mul,tangential,dot_add,dot_flip e n,
      he.perp,mul_zero,add_zero] at hl
    exact hl
  have hi : Integrable (out δ n) μ := by
    apply Integrable.of_bound (out_meas δ n).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (out_bounds _ _ _).1]
      exact (out_bounds _ _ _).2
  refine le_trans ?_ (add_le_add ht le_rfl)
  rw [dot_mean (clipped_unit hn hu δ),dot_mean hu,
    integral_map (clip_meas δ n).aemeasurable (by
      apply Measurable.aestronglyMeasurable; unfold colDot; fun_prop),
    ← integral_const_mul,← integral_add (unit_dot_int hu e) (hi.const_mul _)]
  have hx : Integrable (fun u => colDot e (clip δ n u)) μ := by
    apply (integrable_map_measure (unit_dot_int (clipped_unit hn hu δ) e).1
      (clip_meas δ n).aemeasurable).mp (unit_dot_int (clipped_unit hn hu δ) e)
  apply integral_mono_ae hx ((unit_dot_int hu e).add (hi.const_mul _))
  filter_upwards [hu] with u h
  simp only [clip,out,Pi.add_apply]
  split
  · linarith only [(abs_le.mp (dot_abs he.unit h)).1,(abs_le.mp (dot_abs he.unit hn)).2]
  simp

private theorem tang_displacement (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1) (δ : ℝ) :
    tang (μ.map (clip δ n)) n ≤ tang μ n + 2 * ∫ u, out δ n u ∂μ := by
  by_cases hz : tangential n (meanDir (μ.map (clip δ n))) = 0
  · rw [tang,(strength_zero_iff _).mpr hz]
    exact add_nonneg (sqrt_nonneg _) (mul_nonneg (by norm_num)
      (integral_nonneg fun _ => (out_bounds _ _ _).1))
  obtain ⟨he,hh⟩ := normalize_tangent hn _ hz
  rw [tang,← hh]
  exact projected hn hu he δ

/-- Appendix G.1. The clipped posterior has controlled tangential mean,
a smaller squared chord, and the stated radial displacement. -/
theorem clipped_moments (j : Fin k) (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (hp : 0 < mass b n f) (δ : ℝ) :
    let ν := (law b n f).map (clip δ n)
    tang ν n ^ 2 ≤ 2 * D b n f ^ 2 + 8 * q₀ δ b n f ∧
    second ν n ≤ V₂ b n f ∧ colDot n (meanDir ν) - 1 = -(second ν n)/2 := by
  let _ := law_prob j hn hl hm hp
  have hu := law_unit j b n f
  refine ⟨?_,(second_decreases hn hu δ).trans_eq (law_second n _ hm),
    radial hn (clipped_unit hn hu δ)⟩
  apply (pow_le_pow_left₀ (sqrt_nonneg _) (tang_displacement hn hu δ) 2).trans
  rw [law_tang _ _ hm,law_out _ _ _ hm]
  have hq := q₀_mem hn hl hm j b δ
  linarith only [sq_nonneg (D b n f-2*q₀ δ b n f),mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]

end CLRT.Fisher.Posterior

