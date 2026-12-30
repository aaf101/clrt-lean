module

public import CLRT.CriticalControl
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secant integrals at the critical level

The endpoint contribution in `sec:rapid` is evaluated at its ordinary
value at one. Its difference quotient is an integral on a product space.
Positivity makes the absolute integral on that space exactly the real
part of the quotient, so no extra moment assumption is necessary.
-/

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology CLRT.Singularity
namespace CLRT.Critical

abbrev Segment := Ioc (0:ℝ) 1
abbrev segmentLaw : Measure Segment := Measure.comap Subtype.val volume

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : X → ℂ → ℂ} {f : ℂ → ℂ} {x r : ℝ} {z : ℂ}

def along (F : X → ℂ → ℂ) (x : ℝ) (p : X × Segment) :=
  deriv (F p.1) ∘ towards x p.2

private theorem segment_continuous (ha : AnalyticOnNhd ℂ f (closedBall (x:ℂ) r))
    (hz : z ∈ closedBall (x:ℂ) r) :
    ContinuousOn (fun u => deriv f (towards x u z)) (Icc (0:ℝ) 1) := by
  have hc : Continuous (fun u : ℝ => towards x u z) := by unfold towards; fun_prop
  exact ha.deriv.continuousOn.comp hc.continuousOn (fun _ hu => towards_maps hu hz)

private theorem segment_integrable (ha : AnalyticOnNhd ℂ f (closedBall (x:ℂ) r))
    (hz : z ∈ closedBall (x:ℂ) r) :
    Integrable (fun u : Segment => deriv f (towards x u z)) segmentLaw :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp
    ((segment_continuous ha hz).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- Average the derivative on the whole segment. -/
theorem segment_integral (ha : AnalyticOnNhd ℂ f (closedBall (x:ℂ) r))
    (hz : z ∈ closedBall (x:ℂ) r) :
    (∫ u : Segment, deriv f (towards x u z) ∂segmentLaw) = dslope f x z := by
  rw [integral_subtype_comap measurableSet_Ioc (fun u : ℝ => deriv f (towards x u z))]
  by_cases h : z = x
  · subst z
    simp [towards,dslope_same,Real.volume_real_Ioc]
  have he : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun a : ℝ => f (towards x a z))
      (deriv f (towards x u z) * (z-x)) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hd : HasDerivAt (fun a : ℂ => (x:ℂ) + a * (z-x)) (z-x) (u:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (u:ℂ)).mul_const (z-x)).const_add (x:ℂ))
    exact ((ha _ (towards_maps hu hz)).differentiableAt.hasDerivAt.comp (u:ℂ) hd).comp_ofReal
  have hi : ContinuousOn (fun u => deriv f (towards x u z) * (z-x))
      (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (segment_continuous ha hz).mul continuousOn_const
  have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt he hi.intervalIntegrable
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le zero_le_one] at he'
  rw [dslope_of_ne f h,slope_def_field,eq_div_iff (sub_ne_zero.mpr h)]
  simpa [towards] using he'

private theorem along_measurable (hr : 0 < r)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, AEStronglyMeasurable (fun p => F p t) μ)
    (hz : z ∈ closedBall (x:ℂ) (r/2)) :
    AEStronglyMeasurable (fun p => along F x p z) (μ.prod segmentLaw) := by
  have hp (p : X × Segment) : towards x (p.2:ℝ) z ∈ ball (x:ℂ) r :=
    closedBall_subset_ball (half_lt_self hr) (towards_maps (Ioc_subset_Icc_self p.2.2) hz)
  have he : (fun p => along F x p z) =
      (fun p : X × Segment => ∑' j : ℕ, coeff (deriv (F p.1)) x j *
        (towards x p.2 z - x)^j) :=
    funext fun p => (coeff_series (ha p.1).deriv (hp p)).tsum_eq.symm
  rw [he]
  apply AEStronglyMeasurable.tsum
  intro j
  have hd := derivative_sections hr ha hm (j+1)
  simp only [iteratedDeriv_succ'] at hd
  have hc : Measurable (fun p : X × Segment => (towards x p.2 z - x)^j) := by
    unfold towards
    fun_prop
  simp only [coeff,div_eq_mul_inv]
  exact (hd.comp_fst.mul_const _).mul hc.aestronglyMeasurable

private theorem segment_norm (ha : AnalyticOnNhd ℂ f (closedBall (x:ℂ) r))
    (hz : z ∈ closedBall (x:ℂ) r)
    (hp : ∀ u : Segment, (deriv f (towards x u z)).im = 0 ∧
      0 < (deriv f (towards x u z)).re) :
    (∫ u : Segment, ‖deriv f (towards x u z)‖ ∂segmentLaw) = (dslope f x z).re := by
  rw [← segment_integral ha hz,← RCLike.re_to_complex,← integral_re (segment_integrable ha hz)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hu : ((deriv f (towards x u z)).re:ℂ) = deriv f (towards x u z) :=
    Complex.ext rfl (by simp [(hp u).1])
  exact (congrArg norm hu.symm).trans (Complex.norm_of_nonneg (hp u).2.le)

/-- Left integrability of the original family, including its endpoint,
implies joint integrability of the derivative family in the secant. -/
theorem along_integrable (hr : 0 < r)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hm : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ)
    (hx : Integrable (fun p => F p x) μ)
    (hp : ∀ p : X × Segment, ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) (r/2) →
      (along F x p t).im = 0 ∧ 0 < (along F x p t).re) :
    ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => along F x p t) (μ.prod segmentLaw) := by
  filter_upwards [hm,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((Complex.continuous_ofReal.tendsto x) (closedBall_mem_nhds _ (half_pos hr)))] with t ht ht' hz
  change (t:ℂ) ∈ closedBall (x:ℂ) (r/2) at hz
  have hi := closedBall_subset_closedBall (half_lt_self hr).le hz
  refine (integrable_prod_iff (along_measurable hr ha
    (hm.mono (fun _ h => h.aestronglyMeasurable)) hz)).mpr
      ⟨ae_of_all _ (fun p => segment_integrable (ha p) hi),?_⟩
  have he : (t:ℂ) ≠ x := Complex.ofReal_injective.ne (show t < x from ht').ne
  refine ((ht.sub hx).div_const ((t:ℂ)-x)).re.congr (ae_of_all _ fun p => ?_)
  dsimp only [Pi.sub_apply]
  rw [show (∫ u : Segment, ‖along F x (p,u) t‖ ∂segmentLaw) =
    (dslope (F p) x t).re from segment_norm (ha p) hi (fun u => hp (p,u) t hz),
    dslope_of_ne _ he,slope_def_field]
  rfl

/-- Complex sections of the product integral recover the secant. -/
theorem secant_of_along [SFinite μ]
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    (hz : z ∈ closedBall (x:ℂ) r)
    (hi : Integrable (fun p => along F x p z) (μ.prod segmentLaw)) :
    Integrable (fun p => dslope (F p) x z) μ ∧
    (∫ p, along F x p z ∂μ.prod segmentLaw) = ∫ p, dslope (F p) x z ∂μ := by
  have he : (fun p => ∫ u, along F x (p,u) z ∂segmentLaw) =
      (fun p => dslope (F p) x z) :=
    funext fun p => segment_integral (ha p) hz
  rw [← he]
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

end CLRT.Critical
