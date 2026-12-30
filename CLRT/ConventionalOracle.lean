module

public import CLRT.ConventionalCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Value of knowing the direction on the local path following `thm:rates`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
namespace CLRT.Conventional
open Rates FirstOrder

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

/-- Difference between known-direction power and CLRT power along the path. -/
def directionGap (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+2) → ℝ) (h t : ℝ) :=
  1 - miss (zStar hα) h - power (structuralLaw figure (n+2)) (clrtLevel n hα).1 (path u h t)

def directionConstant (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (h : ℝ) :=
  (((n:ℝ)+1)/2 * (h * (gaussianPDFReal 0 1 (zStar hα - h) -
    gaussianPDFReal 0 1 (zStar hα + h)))) / (4/3)

private theorem density_lt {x y : ℝ} (h : y^2 < x^2) :
    gaussianPDFReal 0 1 x < gaussianPDFReal 0 1 y := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)

theorem directionConstant_pos (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {h : ℝ} (hh : h ≠ 0) :
    0 < directionConstant n hα h := by
  have hz := (zStar_spec hα).1
  unfold directionConstant
  refine div_pos (mul_pos (by positivity) ?_) (by norm_num)
  rcases lt_or_gt_of_ne hh with hp|hp
  · exact mul_pos_of_neg_of_neg hp (sub_neg.mpr
      (density_lt (by nlinarith [mul_neg_of_pos_of_neg hz hp])))
  · exact mul_pos hp (sub_pos.mpr (density_lt (by nlinarith [mul_pos hz hp])))

/-- After `thm:rates`, the oracle advantage is asymptotic to a positive constant divided by
concentration, for every nonzero local shift. The direction may vary. -/
theorem directionGap_limit (hα : α ∈ Ioo (0:ℝ) 1)
    (u : ℝ → Fin (n+2) → ℝ) (hu : ∀ t, colSq (u t) = 1) (h : ℝ) :
    Tendsto (fun t => t * directionGap hα (u t) h t) atTop (𝓝 (directionConstant n hα h)) := by
  have ht : Tendsto (shift h) atTop (comap (fun b => |b|) atTop) :=
    tendsto_comap_iff.mpr (tendsto_atTop_mono (fun t => le_abs_self _) (shift_top h))
  have hl := ((Oracle.direction_limit n hα (u 0) (hu 0) h).comp ht).div (shift_scaling h)
    (by norm_num)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(shift_top h).eventually
    (eventually_gt_atTop (0:ℝ))] with t ht' hs
  simp only [Pi.div_apply,Function.comp_apply,directionGap,power,path_law _ _ ht']
  rw [meanPower_independent _ _ _ (hu 0) (hu t),sub_right_comm]
  change shift h t ^ 2 * (1 - miss (zStar hα) h - meanPower (knownRule n hα) h
    (shift h t) (u t)) / (shift h t ^ 2 / t) = t * (1 - miss (zStar hα) h -
      meanPower (knownRule n hα) h (shift h t) (u t))
  field_simp


/-- A positive first-order limit for the denominator leaves the negative
log rate of the numerator unchanged. -/
theorem log_fraction {f g : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hr : r < 0)
    (hf : Tendsto (fun t => Real.log (f t) / t) atTop (𝓝 r))
    (hg : Tendsto (fun t => t * g t) atTop (𝓝 c)) :
    Tendsto (fun t => Real.log (f t / g t) / t) atTop (𝓝 r) := by
  have hl : Tendsto (fun t => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he := (hf.sub ((hg.log hc.ne').div_atTop tendsto_id)).add hl
  rw [sub_zero,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hf.eventually (eventually_lt_nhds hr),
      hg.eventually (eventually_gt_nhds hc)] with t ht hft hgt
  have hfn : f t ≠ 0 := by
    intro h
    simp [h] at hft
  have hgn := (mul_ne_zero_iff.mp hgt.ne').2
  simp only [id_eq,Real.log_mul ht.ne' hgn,Real.log_div hfn hgn]
  ring

end CLRT.Conventional
