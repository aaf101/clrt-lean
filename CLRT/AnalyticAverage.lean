module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
namespace CLRT

private theorem interior_lip {x : ℂ} {r B : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball x (3*r)))
    (hb : ∀ y ∈ ball x (3*r), ‖f y‖ ≤ B) :
    LipschitzOnWith (Real.nnabs ((B+B)/(2*r))) f (ball x r) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have hz' := mem_ball.mp hz
  have hsub : ball z (2*r) ⊆ ball x (3*r) :=
    ball_subset_ball' (by linarith)
  have hmaps : MapsTo f (ball z (2*r)) (closedBall (f z) (B+B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have hz₀ : z ∈ ball z (2*r) := mem_ball_self (by linarith)
    exact (norm_sub_le _ _).trans (add_le_add (hb w (hsub hw)) (hb z (hsub hz₀)))
  have hy' : y ∈ ball z (2*r) := by
    rw [mem_ball]
    linarith [dist_triangle y x z, mem_ball.mp hy, dist_comm x z]
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hsub) hmaps hy').trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg

/-- Differentiation of the complex averages in `lem:exact` and
`sec:boundary`. Only the integrands need a common local envelope.
The derivative bound follows by shrinking the disk. -/
theorem analytic_integral_on {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set ℂ} (hD : IsOpen D) {F : ℂ → Ω → ℂ}
    (hm : ∀ y, AEStronglyMeasurable (F y) μ)
    (hd : ∀ p, DifferentiableOn ℂ (fun y => F y p) D)
    (hb : ∀ x ∈ D, ∃ b : Ω → ℝ, Integrable b μ ∧
      ∃ s ∈ 𝓝 x, ∀ᵐ p ∂μ, ∀ y ∈ s, ‖F y p‖ ≤ b p) :
    AnalyticOnNhd ℂ (fun z => ∫ p, F z p ∂μ) D := by
  refine DifferentiableOn.analyticOnNhd ?_ hD
  intro x hx
  obtain ⟨b, hi, s, hs, hu⟩ := hb x hx
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hD.mem_nhds hx))
  let r := t/3
  have hr : 0 < r := by unfold r; linarith
  have hin : ball x (3*r) ⊆ s ∩ D := by
    rw [show 3*r = t by unfold r; ring]
    exact ht'
  let g (p : Ω) := deriv (fun y => F y p) x
  have hg (p : Ω) : HasDerivAt (fun y => F y p) (g p) x :=
    ((hd p x hx).differentiableAt (hD.mem_nhds hx)).hasDerivAt
  have hm' : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t p => t⁻¹ • (F (x+t) p - F x p))
      (fun t => ((hm (x+t)).sub (hm x)).const_smul (t⁻¹))
      (ae_of_all _ fun p => hasDerivAt_iff_tendsto_slope_zero.mp (hg p))
  have hint := hi.mono' (hm x) (hu.mono fun p hp => hp _ (mem_of_mem_nhds hs))
  have hip : Integrable (fun p => (b p + b p)/(2*r)) μ := (hi.add hi).div_const _
  have hlip : ∀ᵐ p ∂μ, LipschitzOnWith (Real.nnabs ((b p+b p)/(2*r)))
      (fun y => F y p) (ball x r) := by
    filter_upwards [hu] with p hp
    exact interior_lip hr ((hd p).mono (hin.trans inter_subset_right))
      (fun y hy => hp y (hin hy).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (ball_mem_nhds _ hr)
    (Eventually.of_forall hm) hint hm' hlip hip (ae_of_all _ hg)).2.differentiableAt.differentiableWithinAt

end CLRT
