module

public import CLRT.LaplaceSlope
public import CLRT.LaplaceTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Rewriting the trial error as a fixed point residual in `lem:cal`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Laplace

/-- The fixed point kernel for a perturbation w of the limiting cutoff c. -/
def B (n : ℕ) (c : ℝ) (w r : ℂ) := (-1 / slopeG c w) * A n (c+w) r

theorem B_disk (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ R b : ℝ, 0 < R ∧ 0 < b ∧
      (∀ w ∈ ball (0:ℂ) R, b ≤ ‖slopeG c w‖) ∧
      Regular (ball 0 R) (ball 0 1) (B n c) := by
  obtain ⟨R,b,hR,hb,h,hd⟩ := slope_disk hc
  refine ⟨R,b,hR,hb,fun w hw => (h w hw).2,?_⟩
  have ha : Regular (ball (0:ℂ) R) (ball 0 1) (fun w r => A n (c+w) r) := by
    refine ⟨isOpen_ball,isOpen_ball,(A_regular n).continuous.comp
      (f := fun p : ℂ × ℂ => ((c:ℂ)+p.1,p.2)) (by fun_prop)
        (fun _ hp => ⟨(h _ hp.1).1,hp.2⟩),?_,fun w hw => (A_regular n).right _ (h w hw).1⟩
    intro r hr w hw
    exact ((A_regular n).left r hr _ (h w hw).1).comp
      (f := fun z : ℂ => (c:ℂ)+z) (analyticAt_const.add analyticAt_id)
  have hg : AnalyticOnNhd ℂ (fun w => -1 / slopeG c w) (ball 0 R) :=
    fun w hw => analyticAt_const.div (hd w hw) (norm_pos_iff.mp (hb.trans_le (h w hw).2))
  have hi : Regular (ball (0:ℂ) R) (ball 0 1) (fun w _ => -1 / slopeG c w) :=
    ⟨isOpen_ball,isOpen_ball,hg.continuousOn.comp continuous_fst.continuousOn
      (fun _ hp => hp.1),fun _ _ => hg,fun _ _ => analyticOnNhd_const⟩
  exact hi.mul ha


theorem B_zero (n : ℕ) {c : ℝ} (hc : 0 < c) :
    B n c 0 0 = (((n:ℝ)+1)*c/2:ℝ) := by
  rw [B,slopeG,add_zero,dslope_same,A,mul_zero,zero_div,Complex.exp_zero,
    one_mul,H_first n hc]
  have hn := slope_ne_zero hc
  push_cast
  field_simp

theorem B_real (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ w : ℝ in 𝓝 0, ∀ y ∈ Ico (0:ℝ) 1, (B n c w y).im = 0 := by
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hc)] with w hw
  intro y hy
  have hp : 0 < c+w := by linarith
  rw [B,slopeG,← Complex.ofReal_add,A,← Complex.ofReal_neg,← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_exp,
    ← Complex.conj_eq_iff_im,map_mul,map_div₀,map_neg,map_one,
    Complex.conj_eq_iff_im.mpr (slope_real hc hp),map_mul,Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr (H_real_deriv n _ hp hy)]


theorem residual (n : ℕ) (t d c y : ℝ)
    (hn : slopeG c ((y:ℂ)-c) ≠ 0) :
    ‖((y:ℂ)-c) - LT t d (B n c ((y:ℂ)-c))‖ * ‖slopeG c ((y:ℂ)-c)‖ =
      ‖G c - G y - LT t d (A n y)‖ := by
  have he : LT t d (B n c ((y:ℂ)-c)) =
      (-1 / slopeG c ((y:ℂ)-c)) * LT t d (A n y) := by
    rw [LT,LT,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [B]
    rw [add_sub_cancel,mul_left_comm]
  have hg : ((y:ℂ)-c) * slopeG c ((y:ℂ)-c) = G y - G c := by
    rw [slopeG,add_sub_cancel,← smul_eq_mul,sub_smul_dslope]
  rw [he,← norm_mul,sub_mul,hg,mul_right_comm (-1 / _),div_mul_cancel₀ _ hn,
    ← norm_neg (G c - _ - _)]
  congr 1
  ring

end CLRT.Laplace
