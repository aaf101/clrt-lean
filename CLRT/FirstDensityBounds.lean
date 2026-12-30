module

public import CLRT.FirstDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.FirstOrder.DensityBand
open Inversion

variable {C : Coordinates} {w p : ℝ → ℝ} {ε B : ℝ} {F : ℝ × ℝ → ℝ}

private theorem density_integrable (hi : (∫ β, w β) = 1) : Integrable w volume := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hi)

private theorem profile_integrable (C : Coordinates) (hi : (∫ β, w β) = 1)
    (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    Integrable (fun β => F (coefficient C β)*w β) volume := by
  refine (density_integrable hi).bdd_mul (c := 1)
    (hm.comp (coefficient_continuous C).measurable).aestronglyMeasurable ?_
  apply ae_of_all
  intro β
  rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
  exact (hb _).2

/-- The lower comparison in `sec:firstproof`, uniform in the competing rule. -/
theorem lower (h : DensityBand C w ε B p) (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    {F : ℝ × ℝ → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    (∫ s, F (s,branch C s)*p s) ≤ ∫ β, F (coefficient C β)*w β := by
  rw [← h.change]
  exact setIntegral_le_integral (profile_integrable C hi hm hb)
    (ae_of_all _ fun β => mul_nonneg (hb _).1 (hn β))

private theorem tail_bound {R K γ s : ℝ} (hε : 0 < ε) (hs : ε ≤ |s|)
    (hK : 0 ≤ K) (hγ : 0 < γ) :
    K*Real.exp (-γ*(R*s)^2) ≤ K*Real.exp (-(γ*ε^2)*R^2) := by
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  have hu := pow_le_pow_left₀ hε.le hs 2
  rw [sq_abs] at hu
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ γ*R^2 by positivity)]


/-- The entire contribution of the complementary coefficient region in
`sec:firstproof` is exponentially small, without a tail condition on w. -/
theorem upper (h : DensityBand C w ε B p) (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    {F : ℝ × ℝ → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0:ℝ) 1)
    {R K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) (he : ∀ x, F x ≤ K * Real.exp (-γ*(R*x.1)^2)) :
    (∫ β, F (coefficient C β)*w β) ≤
      (∫ s, F (s,branch C s)*p s) + K*Real.exp (-(γ*ε^2)*R^2) := by
  let S := {β | |(coefficient C β).1| < ε}
  have hS : MeasurableSet S := measurableSet_lt
    (coefficient_continuous C).fst.abs.measurable measurable_const
  have hh := profile_integrable C hi hm hb
  rw [← integral_add_compl hS hh,← h.change]
  apply add_le_add le_rfl
  let D := K*Real.exp (-(γ*ε^2)*R^2)
  have hd := (density_integrable hi).const_mul D
  have hu : (∫ β, D*w β) = D := by rw [integral_const_mul,hi,mul_one]
  apply le_trans _ ((setIntegral_le_integral (s := Sᶜ) hd
    (ae_of_all _ fun β => mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (hn β))).trans_eq hu)
  apply setIntegral_mono_on hh.restrict hd.restrict hS.compl
  intro β hβ
  have hs : ε ≤ |(coefficient C β).1| := le_of_not_gt hβ
  exact mul_le_mul_of_nonneg_right ((he _).trans (tail_bound h.pos hs hK hγ)) (hn _)

end CLRT.FirstOrder.DensityBand

namespace CLRT.FirstOrder
open Inversion

/-- For any fixed neighborhood of the null, coefficients outside it
have first-axis signal bounded away from zero relative to R. -/
theorem signal_away (C : Coordinates) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ β : ℝ, δ ≤ |β-C.β₀| → e ≤ |(coefficient C β).1| := by
  have h := (Band.inverse_smooth C).continuousAt.eventually
    (ball_mem_nhds (Band.inverse C 0) hδ)
  obtain ⟨e,he,hg⟩ := Metric.eventually_nhds_iff.mp ((Band.chart C).and h)
  refine ⟨e,he,?_⟩
  intro β hβ
  by_contra! hn
  have hs : dist (coefficient C β).1 0 < e := by rwa [dist_zero_right,Real.norm_eq_abs]
  obtain ⟨hu,hv⟩ := hg hs
  have hv' := mem_ball.mp hv
  rw [(hu.2.2 β rfl).2,Band.inverse_zero,Real.dist_eq] at hv'
  exact hβ.not_gt hv'

end CLRT.FirstOrder

