module

public import CLRT.WindowRoot
public import CLRT.WindowLimit
public import CLRT.HolomorphicRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Metric Set
namespace CLRT.Scale

private theorem uniform_integral (n : ℕ) (x r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ Ioo (0:ℝ) (1/2), ∀ᶠ A : ℝ in atTop,
      ∀ w ∈ ball (0:ℂ) b, ∀ z ∈ closedBall (0:ℂ) (2*r),
        ‖windowIntegral n A w (x+z) - radialCDF 0 (x+z)‖ ≤ δ := by
  by_contra! hn
  have hb (j : ℕ) : 1/((j:ℝ)+3) ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨by positivity,?_⟩
    gcongr
    linarith [(Nat.cast_nonneg (α := ℝ) j)]
  have hbad (j : ℕ) : ∃ A : ℝ, j ≤ A ∧
      ∃ w ∈ ball (0:ℂ) (1/((j:ℝ)+3)), ∃ z ∈ closedBall (0:ℂ) (2*r),
        δ < ‖windowIntegral n A w (x+z) - radialCDF 0 (x+z)‖ := by
    obtain ⟨A,h,hA⟩ := ((hn _ (hb j)).and_eventually (eventually_ge_atTop (j:ℝ))).exists
    exact ⟨A,hA,h⟩
  choose A hA w hw z hz he using hbad
  have ht : Tendsto A atTop atTop := tendsto_atTop_mono hA tendsto_natCast_atTop_atTop
  have ht' : Tendsto w atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => (mem_ball_zero_iff.mp (hw j)).le)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))
        tendsto_natCast_atTop_atTop)
  obtain ⟨u,_,p,hp,hu⟩ := (isCompact_closedBall (0:ℂ) (2*r)).tendsto_subseq hz
  have hs := hu.const_add (x:ℂ)
  have h₁ := windowIntegral_limit n (ht.comp hp.tendsto_atTop) (ht'.comp hp.tendsto_atTop) hs
  have h₂ := (radialCDF_analytic 0 _).continuousAt.tendsto.comp hs
  have h₃ := (h₁.sub h₂).norm
  rw [sub_self,norm_zero] at h₃
  obtain ⟨j,hj⟩ := (h₃.eventually (gt_mem_nhds hδ)).exists
  exact (he (p j)).not_ge hj.le


/-- Appendix C.2. Construct the bounded holomorphic branch on a fixed
disk about zero for all sufficiently large A. The argument uses only
the scaled chi law and the positive slope of its marginal at quantile x. -/
theorem calibration_window (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    CalibrationWindow n α := by
  obtain ⟨c,⟨hc,he⟩,_⟩ := Calibration.exists_unique_marginal (chiCalibration n) hα
  let x := Real.sqrt c
  have hx := Real.sqrt_pos_of_pos hc
  have hq : (chiSqLaw 1).real (Iic (x^2)) = 1-α := by
    rw [show x^2 = c from Real.sq_sqrt hc.le]
    exact he
  obtain ⟨r,δ,hr,hrx,hδ,a,ha,hlin⟩ := window_linear hx hq
  obtain ⟨b,⟨hb,hb'⟩,hd⟩ := uniform_integral n x r hδ
  refine ⟨b/2,max 1 ((x+r/2)^2),half_pos hb,le_max_left _ _,?_⟩
  filter_upwards [hd,window_real n hα hx hq hr,eventually_gt_atTop 0] with A hD hu hA
  have hs (w : ℂ) (hw : w ∈ ball (0:ℂ) b) : ‖w‖ < 1/2 :=
    (mem_ball_zero_iff.mp hw).trans hb'
  have hlin' (w : ℂ) (hw : w ∈ ball (0:ℂ) b) :
      ∀ z ∈ closedBall (0:ℂ) (2*r), ‖windowEquation n α x A w z / a - z‖ ≤ r/4 := by
    apply hlin
    intro z hz
    rw [windowEquation,sub_sub_sub_cancel_right,← windowIntegral_eq n hA (hs w hw)]
    exact hD w hw z hz
  obtain ⟨g,hg,hg'⟩ := MovingRoot.exists_analytic_branch hr ha
    (fun w hw _ => window_analytic n α x A ((hs w hw).trans (by norm_num))) hlin'
  have hsub := closedBall_subset_ball (x := (0:ℂ)) (half_lt_self hb)
  refine ⟨fun w => ((x:ℂ)+g w)^2,fun w hw =>
    (analyticAt_const.fun_add (hg w (hsub hw))).fun_pow 2,?_,?_,?_⟩
  · intro w hw
    apply pow_ne_zero
    intro hf
    have hgw := (hg' w (hsub hw)).1
    rw [show g w = -(x:ℂ) from eq_neg_of_add_eq_zero_right hf,
      norm_neg,Complex.norm_real, Real.norm_of_nonneg hx.le] at hgw
    linarith
  · intro w hw
    rw [norm_pow]
    refine le_trans ?_ (le_max_right _ _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg hx.le]
    exact add_le_add le_rfl (hg' w (hsub hw)).1
  · intro w hw
    have hw' : (w:ℂ) ∈ ball (0:ℂ) b :=
      hsub (mem_closedBall_zero_iff.mpr (by rwa [Complex.norm_real,Real.norm_eq_abs]))
    obtain ⟨hz,hn,h0⟩ := hu w (by linarith)
    rw [← (hg' w hw').2.2.2 _ (mem_closedBall_zero_iff.mpr hn) h0,
      add_sub_cancel,← Complex.ofReal_pow,Real.sq_sqrt (Real.sqrt_pos.mp hz).le]

end CLRT.Scale
