module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace CLRT.Scale

variable {f : ℂ → ℂ} {c z : ℂ} {r K : ℝ}

private theorem slope_bound (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r))
    (hb : ∀ w ∈ closedBall c r, ‖f w‖ ≤ K) :
    ∀ w ∈ closedBall c r, ‖dslope f c w‖ ≤ 2*K/r := by
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds c hr)).mpr hf
  rw [← closure_ball c hr.ne'] at hd
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
  · intro y hy
    rw [frontier_ball _ hr.ne',mem_sphere] at hy
    have hyn : y ≠ c := dist_pos.mp (hy.symm ▸ hr)
    rw [dslope_of_ne _ hyn, slope_def_field, norm_div,← dist_eq_norm y c,hy]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (by linarith only [hb y (mem_closedBall.mpr hy.le),hb c (mem_closedBall_self hr.le)])) hr.le
  · rwa [closure_ball c hr.ne']

/-- Appendix E. Cauchy bounds for the slope and for the second divided
difference are uniform over any family bounded on a common closed disk. -/
theorem pole_taylor (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r))
    (hb : ∀ w ∈ closedBall c r, ‖f w‖ ≤ K) :
    ‖deriv f c‖ ≤ 2*K/r ∧ ∀ z ∈ closedBall c r,
      ‖f z - f c - (z-c)*deriv f c‖ ≤ (4*K/r^2) * ‖z-c‖^2 := by
  have h := slope_bound hr hf hb
  have h' := slope_bound hr
    ((Complex.differentiableOn_dslope (closedBall_mem_nhds c hr)).mpr hf) h
  refine ⟨by simpa only [dslope_same] using h c (mem_closedBall_self hr.le),?_⟩
  intro z hz
  have he : f z - f c - (z-c)*deriv f c = (z-c)^2 * dslope (dslope f c) c z := by
    rw [sq,mul_assoc,← smul_eq_mul (z-c) (dslope _ _ _),sub_smul_dslope,
      dslope_same,mul_sub,← smul_eq_mul (z-c) (dslope _ _ _),sub_smul_dslope]
  rw [he,norm_mul,norm_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (h' z hz).trans_eq
  ring

end CLRT.Scale

