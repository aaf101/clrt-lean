module

public import CLRT.VolterraKernel
public import CLRT.KummerSeriesJoint
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytic dependence of Taylor coefficients in `lem:flat`. -/

@[expose] public section
noncomputable section
open Metric
namespace CLRT.Volterra
open Kummer

private theorem derivative_joint (g : ℂ × ℂ × ℂ → ℂ) (hg : ∀ p, AnalyticAt ℂ g p)
    (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => deriv (fun z => g (q.1,q.2.1,z)) q.2.2) p := by
  let L : (ℂ × ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,0,1)
  apply ((L.analyticAt _).comp (hg p).fderiv).congr
  refine Filter.Eventually.of_forall fun q => ?_
  have hi : HasDerivAt (fun z : ℂ => (q.1,q.2.1,z)) (0,0,1) q.2.2 :=
    (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ q.2.1).prodMk (hasDerivAt_id' _))
  have hd : HasFDerivAt g (fderiv ℂ g q) ((fun z : ℂ => (q.1,q.2.1,z)) q.2.2) :=
    (hg q).differentiableAt.hasFDerivAt
  exact (hd.comp_hasDerivAt q.2.2 hi).deriv.symm

private theorem iterated_joint (m j : ℕ) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ =>
      iteratedDeriv j (fun z => M (q.1+m) (q.2.1*z/2)) q.2.2) p := by
  induction j generalizing p with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h₁ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1 + m) p :=
      analyticAt_fst.add analyticAt_const
    have h₂ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have h₃ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    exact (joint_analytic _).comp₂ h₁ ((h₂.mul h₃).div_const)
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact derivative_joint _ ih p

theorem taylorM_joint (m j : ℕ) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => taylorM q.1 q.2.1 q.2.2 m j) p :=
  (iterated_joint m j p).div_const

/-- `lem:flat`. All Taylor coefficients are uniformly bounded on a bounded
parameter set for each fixed m. Cauchy's estimate uses a unit disk in c. -/
theorem taylorM_bounded (m : ℕ) (S : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s l c : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S →
      ∀ j, ‖taylorM s l c m j‖ ≤ K := by
  have hc := (isCompact_closedBall (0:ℂ) (S+m)).prod
    (isCompact_closedBall (0:ℂ) ((S+1)^2))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn continuous_M.continuousOn
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s l c hs hl hc j
  have ha : AnalyticOnNhd ℂ (fun z => M (s+m) (l*z/2)) (closedBall c 1) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have hu (z) (hz : z ∈ closedBall c 1) : ‖M (s+m) (l*z/2)‖ ≤ K := by
    rw [mem_closedBall,dist_eq_norm] at hz
    apply hK (s+m,l*z/2)
    simp only [Set.mem_prod,mem_closedBall,dist_zero_right]
    refine ⟨(norm_add_le _ _).trans (add_le_add hs (by simp)),?_⟩
    exact argument_norm ((norm_nonneg _).trans hs) hl
      (by linarith only [norm_sub_norm_le z c,hz,hc])
  have hb := Singularity.coeff_bound zero_lt_one ha hu j
  rw [one_pow,div_one] at hb
  exact hb.trans (le_max_right _ _)

end CLRT.Volterra
