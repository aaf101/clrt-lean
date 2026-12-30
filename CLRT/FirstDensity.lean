module

public import CLRT.FirstDensityInverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.FirstOrder
open Inversion

namespace Band

variable {w : ℝ → ℝ} {B ε : ℝ} (C : Coordinates)

private def jac (C : Coordinates) (w : ℝ → ℝ) (s : ℝ) :=
  |deriv (inverse C) s| * w (inverse C s)

private theorem jac_cont (hc : ContinuousAt w C.β₀) :
    ContinuousAt (jac C w) 0 := by
  have hd : ContinuousAt (deriv (inverse C)) 0 :=
    ((inverse_smooth C).derivWithin (m := 0) (by norm_num)).continuousAt
  have hw : ContinuousAt w (inverse C 0) := by rwa [inverse_zero]
  exact hd.abs.mul (hw.comp (inverse_smooth C).continuousAt)

private theorem jac_zero (w : ℝ → ℝ) :
    jac C w 0 = |C.r₂/C.r₁| * w C.β₀ := by
  apply local_jacobian _ _ _ _ C.hr₁ C.hr₂ _ _ (inverse_smooth C).continuousAt (inverse_zero C)
  filter_upwards [chart C] with s hs
  rw [← coefficient_signal,hs.1]

private theorem ball_iff (x : ℝ) : x ∈ ball (0:ℝ) ε ↔ |x| < ε := by
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs]

private theorem truncated_density (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hc : ContinuousAt w C.β₀) (hε : 0 < ε)
    (hb : ∀ s ∈ ball (0:ℝ) ε, jac C w s ≤ B) :
    LocalDensity ((ball (0:ℝ) ε).indicator (jac C w)) B := by
  have hm : Measurable (jac C w) :=
    (continuous_abs.measurable.comp (measurable_deriv (inverse C))).mul (hw.comp (inverse_measurable C))
  have hp (s : ℝ) : 0 ≤ jac C w s := mul_nonneg (abs_nonneg _) (hn _)
  refine ⟨hm.indicator measurableSet_ball,?_,?_,?_⟩
  · rw [integrable_indicator_iff measurableSet_ball]
    have h : IntegrableOn (fun _ : ℝ => B) (ball (0:ℝ) ε) := integrableOn_const
    apply h.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (hp s)]
    exact hb s hs
  · intro s
    by_cases h : s ∈ ball (0:ℝ) ε
    · rw [indicator_of_mem h]
      exact ⟨hp s,hb s h⟩
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,(hp 0).trans (hb 0 (mem_ball_self hε))⟩
  · apply (jac_cont C hc).congr
    filter_upwards [ball_mem_nhds (0:ℝ) hε] with s hs
    exact (indicator_of_mem hs _).symm


private theorem band_change (w : ℝ → ℝ)
    (hR : ∀ s ∈ ball (0:ℝ) ε, coefficient C (inverse C s) = (s,branch C s))
    (hD : ∀ s ∈ ball (0:ℝ) ε, DifferentiableAt ℝ (inverse C) s)
    (hL : ∀ β, |(coefficient C β).1| < ε → inverse C (coefficient C β).1 = β)
    (F : ℝ × ℝ → ℝ) :
    (∫ β in {β | |(coefficient C β).1| < ε}, F (coefficient C β)*w β) =
      ∫ s, F (s,branch C s) * (ball (0:ℝ) ε).indicator (jac C w) s := by
  have he : {β | |(coefficient C β).1| < ε} = inverse C '' (ball (0:ℝ) ε) := by
    ext β
    constructor
    · intro h
      exact ⟨_,(ball_iff _).mpr h,hL β h⟩
    · rintro ⟨s,hs,rfl⟩
      simp only [mem_ofPred_eq,hR s hs]
      exact (ball_iff _).mp hs
  have hi : InjOn (inverse C) (ball (0:ℝ) ε) := by
    intro s hs t ht h
    have hh := (hR s hs).symm.trans ((congrArg (coefficient C) h).trans (hR t ht))
    exact congrArg Prod.fst hh
  rw [he,integral_image_eq_integral_abs_deriv_smul measurableSet_ball
    (fun s hs => (hD s hs).hasDerivAt.hasDerivWithinAt) hi]
  simp_rw [← indicator_mul_right (ball (0:ℝ) ε) (fun s => F (s,branch C s)) (jac C w)]
  rw [integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
  rw [hR s hs,jac,smul_eq_mul]
  ring

end Band


open Band in
/-- The local change of variables from the fixed structural coefficient
density to the standardized signal `s` of `prop:firstorder`. The change of
variables is exact on the band. Only continuity at the null is needed. -/
theorem coefficient_density (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ β, 0 ≤ w β) (hc : ContinuousAt w C.β₀) :
    ∃ ε B p, DensityBand C w ε B p := by
  let B := jac C w 0+1
  have hu := (jac_cont C hc).eventually (gt_mem_nhds (lt_add_one (jac C w 0)))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((chart C).and hu)
  let ε := min r (1/2)
  have hε : 0 < ε := lt_min hr (by norm_num)
  have hsub : ball (0:ℝ) ε ⊆ ball (0:ℝ) r := ball_subset_ball (min_le_left _ _)
  have hh (s : ℝ) (hs : s ∈ ball (0:ℝ) ε) := h (mem_ball.mp (hsub hs))
  have hv (β : ℝ) (hβ : |(coefficient C β).1| < ε) :=
    (hh _ ((ball_iff _).mpr hβ)).1.2.2 β rfl
  refine ⟨ε,B,(ball (0:ℝ) ε).indicator (jac C w),
    hε,(min_le_right _ _).trans_lt (by norm_num),
    truncated_density C hw hn hc hε (fun s hs => (hh s hs).2.le),?_,?_,
    fun β hβ => (hv β hβ).1,
    band_change C w (fun s hs => (hh s hs).1.1) (fun s hs => (hh s hs).1.2.1)
      (fun β hβ => (hv β hβ).2)⟩
  · rw [indicator_of_mem (mem_ball_self hε),jac_zero]
  · intro s hs
    by_contra h'
    rw [indicator_of_notMem (mt (ball_iff s).mp h')] at hs
    exact (lt_irrefl _ hs)

end CLRT.FirstOrder

