module

public import CLRT.SingularityFinite

/-!
# Localizing the kernel at a continuation point

Appendix `sec:logproof` uses kernels defined holomorphically only near
the target interval. Truncation away from this neighborhood permits using
the integral lemmas on maps defined everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → ℂ → ℂ} {G : ℂ → ℂ} {x r b M : ℝ}

private def truncate (x r : ℝ) (g : ℂ → ℂ) (z : ℂ) :=
  open Classical in if z ∈ closedBall (x:ℂ) (r/2) then g z else 0

private theorem truncate_control {g h : ℂ → ℂ} {P : ℝ}
    (hc : Control g h P x r b M) (hr : 0 < r) :
    Control (truncate x r g) h P x (r/4) b M := by
  have hi : closedBall (x:ℂ) (r/4) ⊆ closedBall (x:ℂ) r :=
    closedBall_subset_closedBall (by linarith)
  have he (z) (hz : z ∈ closedBall (x:ℂ) (r/4)) : truncate x r g =ᶠ[𝓝 z] g := by
    have hh : z ∈ ball (x:ℂ) (r/2) :=
      closedBall_subset_ball (by linarith : r/4 < r/2) hz
    filter_upwards [isOpen_ball.mem_nhds hh] with w hw
    simp only [truncate,ball_subset_closedBall hw,ite_true]
  refine ⟨hc.pos,?_,hc.logAnalytic.mono hi,?_,fun z hz => hc.bound z (hi hz),
    ?_,fun t ht => hc.slope t (hi ht)⟩
  · exact fun z hz => (hc.analytic z (hi hz)).congr (he z hz).symm
  · intro z hz
    rw [(he z hz).deriv_eq,(he z hz).eq_of_nhds,hc.deriv_eq z (hi hz)]
  · intro t ht
    rw [(he t ht).eq_of_nhds]
    exact hc.real_pos t (hi ht)


theorem restricted_continuation (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hm : ∀ z ∈ closedBall (x:ℂ) (r/2), AEStronglyMeasurable (fun p => F p z) μ)
    (hc : ∀ p, ∃ h P, Control (F p) h P x r b M)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ ∧ (∫ p, F p t ∂μ) = G t) :
    ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => F p z) μ ∧ (∫ p, F p z ∂μ) = G z := by
  let H := fun p => truncate x r (F p)
  have hm' (z) : AEStronglyMeasurable (fun p => H p z) μ := by
    by_cases hz : z ∈ closedBall (x:ℂ) (r/2)
    · simpa only [H,truncate,hz,ite_true] using hm z hz
    · simp only [H,truncate,hz,ite_false]
      exact aestronglyMeasurable_const
  have hc' (p) : ∃ h P, Control (H p) h P x (r/4) b M := by
    obtain ⟨h,P,hp⟩ := hc p
    exact ⟨h,P,truncate_control hp hr⟩
  have hh := closedBall_mem_nhds (x:ℂ) (half_pos hr)
  have he' : ∀ᶠ t : ℝ in 𝓝[<] x,
      Integrable (fun p => H p t) μ ∧ (∫ p, H p t ∂μ) = G t := by
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds
      ((Complex.continuous_ofReal.tendsto x) hh)] with t ht ht'
    have ht'' : (t:ℂ) ∈ closedBall (x:ℂ) (r/2) := ht'
    simpa only [H,truncate,ht'',ite_true] using ht
  filter_upwards [hh,continuation (by positivity : 0 < r/4) hb hM hm' hc' hg he'] with z hz ht
  simpa only [H,truncate,hz,ite_true] using ht

end CLRT.Singularity

