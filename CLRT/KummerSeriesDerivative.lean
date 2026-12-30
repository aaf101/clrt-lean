module

public import CLRT.KummerSeries
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Parameter derivative of the Kummer function

A Cauchy estimate on the unit circle gives the same exponential
majorant on a slightly larger parameter disk. This yields joint
continuity of the parameter derivative used in `lem:angular`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace CLRT.Kummer

private theorem coeff_entire (j : ℕ) : Differentiable ℂ (fun s => coeff s j) :=
  (ascPochhammer ℂ j).differentiable.div_const _

private theorem near_norm {s w : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (hw : dist w s ≤ 1) :
    ‖w‖ ≤ S + 1 := by
  have h := dist_triangle w s 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith

private theorem deriv_bound {s x : ℂ} {S X : ℝ} (hs : ‖s‖ ≤ S) (hx : ‖x‖ ≤ X) (j : ℕ) :
    ‖deriv (fun t : ℂ => coeff t j * x^j) s‖ ≤ ((1+2*(S+1))*X)^j / j.factorial := by
  have hd : Differentiable ℂ (fun t : ℂ => coeff t j * x^j) := (coeff_entire j).mul_const _
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) zero_lt_one hd.diffContOnCl (fun _ hw =>
      term_bound (near_norm hs (mem_sphere.mp hw).le) hx j)
  simpa only [div_one] using h

/-- `lem:angular`. Differentiate term by term in the first parameter. -/
theorem hasSum_deriv_s (s x : ℂ) :
    HasSum (fun j => deriv (fun t : ℂ => coeff t j * x^j) s)
      (deriv (fun t : ℂ => M t x) s) := by
  exact Complex.hasSum_deriv_of_summable_norm (F := fun j t => coeff t j * x^j)
    (Real.summable_pow_div_factorial ((1+2*(‖s‖+1))*‖x‖))
    (fun j => ((coeff_entire j).mul_const _).differentiableOn)
    isOpen_ball (fun j _ hw => term_bound (near_norm le_rfl (mem_ball.mp hw).le) le_rfl j)
    (mem_ball_self zero_lt_one)

private theorem continuous_term (j : ℕ) :
    Continuous (fun p : ℂ × ℂ => deriv (fun s => coeff s j * p.2^j) p.1) := by
  simp_rw [deriv_mul_const (coeff_entire j _)]
  exact ((coeff_entire j).deriv.continuous.comp continuous_fst).mul (continuous_snd.pow _)

/-- `lem:angular`. The parameter derivative is jointly continuous
in the complex parameter and argument. -/
theorem continuous_deriv_s :
    Continuous (fun p : ℂ × ℂ => deriv (fun s : ℂ => M s p.2) p.1) := by
  simp_rw [← (hasSum_deriv_s _ _).tsum_eq]
  apply continuous_iff_continuousAt.mpr
  intro p
  let S := ‖p.1‖+1
  let X := ‖p.2‖+1
  let D := {q : ℂ × ℂ | ‖q.1‖ ≤ S ∧ ‖q.2‖ ≤ X}
  have hd : D ∈ 𝓝 p :=
    inter_mem ((continuous_fst.norm.tendsto p).eventually (ge_mem_nhds (lt_add_one _)))
      ((continuous_snd.norm.tendsto p).eventually (ge_mem_nhds (lt_add_one _)))
  exact (continuousOn_tsum (s := D) (fun j => (continuous_term j).continuousOn)
    (Real.summable_pow_div_factorial ((1+2*(S+1))*X))
    (fun j _ h => deriv_bound h.1 h.2 j)).continuousAt hd

end CLRT.Kummer
