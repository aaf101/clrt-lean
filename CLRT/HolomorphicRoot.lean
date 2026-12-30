module

public import CLRT.MovingRoot
public import CLRT.ImplicitGraph

/-!
# Holomorphic roots on a common parameter disk

The calibration argument uses a continuous branch of simple zeros.
Local uniqueness in the implicit function theorem ensures that the
continuous selection agrees with an analytic root near every parameter.
-/

@[expose] public section
noncomputable section
open Filter Set Topology Metric

namespace CLRT.MovingRoot

/-- For the continuation in `eq:tiny`, a continuous selection of regular
zeros of a jointly analytic function on an open parameter set is analytic.
Only the points of the selected graph need to be regular. -/
theorem analytic_branch {H : ℂ → ℂ → ℂ} {g : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hg : ContinuousOn g s)
    (hH : ∀ w ∈ s, AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 p.2) (w,g w))
    (he : ∀ w ∈ s, H w (g w) = 0) (hd : ∀ w ∈ s, deriv (H w) (g w) ≠ 0) :
    AnalyticOnNhd ℂ g s := by
  intro w hw
  obtain ⟨f,hf,_,_,hu⟩ := implicit_graph (hH w hw) (hd w hw)
  have hw' := hs.mem_nhds hw
  have ht : Tendsto (fun z => (z,g z)) (𝓝 w) (𝓝 (w,g w)) :=
    tendsto_id.prodMk_nhds (hg.continuousAt hw').tendsto
  refine hf.congr ?_
  filter_upwards [ht.eventually hu, hw'] with z hz hzs
  exact hz ((he z hzs).trans (he w hw).symm)

/-- The uniform approximation used to continue the calibration in `eq:tiny`
produces a single analytic branch on the entire parameter disk. Its value
is a simple root and is the only root in the closed disk of radius r. -/
theorem exists_analytic_branch {H : ℂ → ℂ → ℂ} {a : ℂ} {b r : ℝ}
    (hr : 0 < r) (ha : a ≠ 0)
    (hH : ∀ w ∈ ball (0:ℂ) b, ∀ z : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 p.2) (w,z))
    (he : ∀ w ∈ ball (0:ℂ) b, ∀ z ∈ closedBall (0:ℂ) (2*r), ‖H w z / a - z‖ ≤ r/4) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 b) ∧ ∀ w ∈ ball (0:ℂ) b,
      ‖g w‖ ≤ r/2 ∧ H w (g w) = 0 ∧ deriv (H w) (g w) ≠ 0 ∧
      ∀ z ∈ closedBall (0:ℂ) r, H w z = 0 → z = g w := by
  have hd (w : ℂ) (hw : w ∈ ball (0:ℂ) b) (z : ℂ) : DifferentiableAt ℂ (H w) z := by
    have ht : AnalyticAt ℂ (fun y : ℂ => (w,y)) z := analyticAt_const.prod analyticAt_id
    exact ((hH w hw z).comp_of_eq ht rfl).differentiableAt
  have hc (z : ℂ) : ContinuousOn (fun w => H w z) (ball 0 b) := by
    intro w hw
    have ht : AnalyticAt ℂ (fun y : ℂ => (y,z)) w := analyticAt_id.prod analyticAt_const
    exact ((hH w hw z).comp_of_eq ht rfl).continuousAt.continuousWithinAt
  obtain ⟨g,hg,hh⟩ := exists_branch_of_approx (F := H) (b := fun _ => a)
    hr (fun _ _ => ha) (fun w hw z _ => hd w hw z) he continuousOn_const (fun z _ => hc z)
  exact ⟨g, analytic_branch (H := H) isOpen_ball hg (fun w hw => hH w hw _)
    (fun w hw => (hh w hw).2.1) (fun w hw => (hh w hw).2.2.1), hh⟩

end CLRT.MovingRoot
