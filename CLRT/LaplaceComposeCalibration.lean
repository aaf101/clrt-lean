module

public import CLRT.LaplaceCompose
public import CLRT.LaplaceCalibration
import Mathlib.Tactic.Positivity

/-!
# The actual cutoff in the Kummer kernel expansion

Specialize the analytic composition estimate to the same density C₀
and the same truncation endpoint as in the Volterra equations.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
namespace CLRT.Laplace
open Volterra Kummer

/-- `lem:flat`. Uniform moving-critical-value approximation for every
row, on bounded sets of the complex parameters s and l. -/
theorem calibration_kernel (n : ℕ) {α d : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hd : d ∈ Ioo (0:ℝ) 1) (S : ℝ) (hS : 0 ≤ S) :
    let c := zStar hα^2
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop, ∀ s l : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ∀ m : ℕ,
      ‖M (s+m) (l*knownCritical n α q/2) - M (s+m) (l*c/2) -
        LT (q/2) d (kernel_M (C₀ n hα) s l c m)‖ ≤
        C * Real.exp (C * Real.sqrt (m+1)) * Real.exp (-(q/2)*d) := by
  intro c
  obtain ⟨ha,_,_,he⟩ := lemma_cal n hα
  obtain ⟨A,hA,herr⟩ := he d hd
  have hc : ContinuousOn (fun x : ℝ => C₀ n hα x) (Icc 0 d) :=
    ha.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => by
        rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
        exact hx.2.trans_lt hd.2)
  obtain ⟨K,hf⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK := (norm_nonneg _).trans (hf 0 ⟨le_rfl,hd.1.le⟩)
  obtain ⟨C,hC,hu⟩ := kernel_M_error hd.1 hK hA.le hc hf (max S ‖(c:ℂ)‖)
    (hS.trans (le_max_left _ _))
  have hc' : Tendsto (knownCritical n α) atTop (𝓝 c) := FirstOrder.cutoff_limit (n+1) hα
  have hδ : Tendsto (fun q => (knownCritical n α q:ℂ) - (c:ℂ)) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp hc').sub_const (c:ℂ)
  have ht : Tendsto (fun q : ℝ => K/(q/2)) atTop (𝓝 0) :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).const_div_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [herr,eventually_gt_atTop 0,
    hδ.eventually (closedBall_mem_nhds 0 (by norm_num : (0:ℝ) < 1/4)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with q heq hq hq' hb
  intro s l hs hl m
  rw [dist_zero_right] at hq'
  have hlt := (LT_bound hd.1.le (half_pos hq) hK hf).trans hb.le
  have h := hu (half_pos hq).le hq' hlt heq s l c
    (hs.trans (le_max_left _ _)) (hl.trans (le_max_left _ _)) (le_max_right _ _) m
  rwa [add_sub_cancel] at h

end CLRT.Laplace
