module
public import CLRT.HalfLineSeries
import all CLRT.LaplaceCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The full half-line expansion for every Kummer index in Appendix J.3 (`lem:flat`). -/
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace CLRT.Laplace.HalfLine
open Volterra Singularity Kummer
variable {d t K N ρ : ℝ} {c : ℂ} {f g : ℂ → ℂ}

private theorem right_series (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hρ : 0 < ρ) (hN : 0 ≤ N) (ha : AnalyticOnNhd ℂ g (closedBall c ρ))
    (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N) (hs : K/t ≤ ρ/4) :
    let H := damp t (Volterra.kernel (zeroExtend d f) (Singularity.coeff g c))
    IntegrableOn H (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), ‖H x‖) ≤ N ∧
      (∫ x in Ioi (0:ℝ), H x) = g (c + LT t d f) - g c := by
  intro H
  obtain ⟨hi,hu,he⟩ := full_series hd ht hK hc hf hρ hN ha hb hs
  have hz (x : ℝ) (hx : x ∉ Ici (0:ℝ)) : H x = 0 := by
    have hn := not_le.mp (show ¬ 0 ≤ x from hx)
    simp [H,damp,Volterra.kernel,vanish _ _ _ hn]
  refine ⟨hi.integrableOn,(setIntegral_le_integral hi.norm
    (ae_of_all _ fun _ => norm_nonneg _)).trans hu,?_⟩
  rw [← integral_Ici_eq_integral_Ioi,setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact he


private theorem kernel_exact (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K) (S : ℝ) (hS : 0 ≤ S) :
    ∃ D : ℝ, 0 < D ∧ ∀ {t : ℝ} {δ : ℂ}, 0 < t → K/t ≤ 1/4 → ‖δ‖ ≤ 1/4 →
      ∀ s l c : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ‖c‖ ≤ S → ∀ m : ℕ,
      let H := damp t (kernel_M (zeroExtend d f) s l c m)
      let L := D * Real.exp (D*Real.sqrt (m+1))
      IntegrableOn H (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), ‖H x‖) ≤ L ∧
      ‖M (s+m) (l*(c+δ)/2) - M (s+m) (l*c/2) - (∫ x in Ioi (0:ℝ), H x)‖ ≤
        2*L*‖δ - LT t d f‖ := by
  obtain ⟨D,hD,hu⟩ := M_upper hS (show 0 ≤ S+1 by positivity)
  refine ⟨D,hD,?_⟩
  intro t δ ht hs hδ s l c h₁ h₂ h₃ m H L
  let g (z : ℂ) := M (s+m) (l*z/2)
  have ha : AnalyticOnNhd ℂ g (closedBall c 1) :=
    fun _ _ => analytic_M analyticAt_const
      ((analyticAt_const.mul analyticAt_id).div analyticAt_const two_ne_zero)
  have hb (z : ℂ) (hz : z ∈ closedBall c 1) : ‖g z‖ ≤ L := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hu _ _ h₁ (argument_norm hS h₂ (by linarith [norm_sub_norm_le z c])) m
  have hn : 0 ≤ L := mul_nonneg hD.le (Real.exp_pos _).le
  obtain ⟨hi,hb',he⟩ := right_series hd ht hK hc hf zero_lt_one hn ha hb hs
  refine ⟨hi,hb',?_⟩
  change (∫ x in Ioi (0:ℝ), H x) = g (c + LT t d f) - g c at he
  change ‖g (c+δ) - g c - _‖ ≤ _
  rw [he,sub_sub_sub_cancel_right]
  exact (argument_change zero_lt_one ha hb hδ ((LT_bound hd ht hK hf).trans hs)).trans_eq
    (by ring)

/-- Appendix J.3, `lem:flat`. A single damping threshold works for all
indices and parameters on a bounded set. The upper integration limit is
infinite even though the calibration input vanishes beyond d. -/
theorem calibration (n : ℕ) {α d : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hd : d ∈ Ioo (0:ℝ) 1) (S : ℝ) (hS : 0 ≤ S) :
    let c := zStar hα^2
    let F := zeroExtend d (C₀ n hα)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      (∫ x, ‖damp (q/2) F x‖) ≤ 1/4 ∧
      ∀ s l : ℂ, ‖s‖ ≤ S → ‖l‖ ≤ S → ∀ m : ℕ,
        let H := damp (q/2) (kernel_M F s l c m)
        let L := C * Real.exp (C * Real.sqrt (m+1))
        IntegrableOn H (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), ‖H x‖) ≤ L ∧
        ‖M (s+m) (l*knownCritical n α q/2) - M (s+m) (l*c/2) -
          (∫ x in Ioi (0:ℝ), H x)‖ ≤ L * Real.exp (-(q/2)*d) := by
  intro c F
  obtain ⟨ha,_,_,he⟩ := lemma_cal n hα
  obtain ⟨A,hA,herr⟩ := he d hd
  have hc : ContinuousOn (fun x : ℝ => C₀ n hα x) (Icc 0 d) :=
    ha.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => by
        rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
        exact hx.2.trans_lt hd.2)
  obtain ⟨K,hf⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hK := (norm_nonneg _).trans (hf 0 ⟨le_rfl,hd.1.le⟩)
  obtain ⟨D,hD,hu⟩ := kernel_exact hd.1.le hK hc hf (max S ‖(c:ℂ)‖)
    (hS.trans (le_max_left _ _))
  let C := D + 2*A*D
  have hDC : D ≤ C := le_add_of_nonneg_right (by positivity)
  have hC := hD.trans_le hDC
  have hc' : Tendsto (knownCritical n α) atTop (𝓝 c) := FirstOrder.cutoff_limit (n+1) hα
  have hδ : Tendsto (fun q => (knownCritical n α q:ℂ) - (c:ℂ)) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp hc').sub_const (c:ℂ)
  have ht : Tendsto (fun q : ℝ => K/(q/2)) atTop (𝓝 0) :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).const_div_atTop _
  refine ⟨C,hC,?_⟩
  filter_upwards [herr,eventually_gt_atTop 0,
    hδ.eventually (closedBall_mem_nhds 0 (by norm_num : (0:ℝ) < 1/4)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with q heq hq hq' hb
  refine ⟨(mass hd.1.le (half_pos hq) hK hc hf).trans hb.le,?_⟩
  intro s l hs hl m H L
  rw [dist_zero_right] at hq'
  obtain ⟨hi,hb',he'⟩ := hu (half_pos hq) hb.le hq' s l c
    (hs.trans (le_max_left _ _)) (hl.trans (le_max_left _ _)) (le_max_right _ _) m
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hDC
    (Real.sqrt_nonneg ((m:ℝ)+1)))
  refine ⟨hi,hb'.trans (mul_le_mul hDC hx (Real.exp_pos _).le hC.le),?_⟩
  rw [add_sub_cancel] at he'
  apply (he'.trans (mul_le_mul_of_nonneg_left heq (by positivity))).trans
  have hy := mul_le_mul (show 2*A*D ≤ C from le_add_of_nonneg_left hD.le)
    hx (Real.exp_pos _).le hC.le
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hy (Real.exp_pos (-(q/2)*d)).le]

end CLRT.Laplace.HalfLine
