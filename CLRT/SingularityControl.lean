module

public import CLRT.SingularityPositiveDef

/-!
# Local data for Appendix `sec:logproof`, Lemma `lem:singularity`

The scaled logarithmic derivative h is holomorphic and uniformly
bounded on a common disk. On the real interval the kernel F is
positive and its logarithmic derivative is at least P times b.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

structure Control (F h : ℂ → ℂ) (P x r b M : ℝ) : Prop where
  pos : 0 < P
  analytic : AnalyticOnNhd ℂ F (closedBall (x:ℂ) r)
  logAnalytic : AnalyticOnNhd ℂ h (closedBall (x:ℂ) r)
  deriv_eq : ∀ z ∈ closedBall (x:ℂ) r, deriv F z = P * (h z * F z)
  bound : ∀ z ∈ closedBall (x:ℂ) r, ‖h z‖ ≤ M
  real_pos : ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (F t).im = 0 ∧ 0 < (F t).re
  slope : ∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → b ≤ (h t).re

end CLRT.Singularity

