module

public import CLRT.AnnulusExpandBoundary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}

theorem kernel_measurable (a : ℝ) (hf : Supported f) (p : Point) :
    Measurable (kernel (n := n) a f p) := by
  have hc : Continuous (fun z : Noise n => radius p (u p • z)) :=
    (rad_cont n).comp (show Continuous (fun z : Noise n => (p,u p • z)) by fun_prop)
  unfold kernel base
  have hr := hc.measurable
  have hm := hf.1.continuous.measurable
  fun_prop

theorem mix_integrable (n : ℕ) (a : ℝ) (hf : Supported f) (p : Point) :
    Integrable (kernel a f p) (gaussian (0:Noise n)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/2:ℝ)) (b := 3)).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  let A := 2 * |a*h p*x p|
  have hA : 0 ≤ A := by unfold A; positivity
  let M := exp (-(a^2)/2) * |C| * cosh (a*√(boundary p))
  have hM : 0 ≤ M := mul_nonneg (by positivity) (cosh_pos _).le
  apply ((exp_envelope (n+2) A 0).const_mul M).mono'
    (kernel_measurable a hf p).aestronglyMeasurable
  filter_upwards with z
  rw [pow_zero,mul_one,kernel,norm_mul]
  by_cases hy : f (radius p (u p • z)) = 0
  · rw [base,hy,mul_zero,zero_mul,norm_zero,zero_mul]
    exact mul_nonneg hM (exp_pos _).le
  have hr : 1/2 ≤ radius p (u p • z) := (hf.2 hy).1
  have hr' : 0 < radius p (u p • z) := (by norm_num : (0:ℝ) < 1/2).trans_le hr
  have he : |x p + (u p • z) 0| ≤ radius p (u p • z) := by
    simpa [shifted,radius] using
      (norm_le_pi_norm (shifted p (u p • z)) 0).trans (sup_norm_le_sqrt _)
  apply mul_le_mul _ _ (norm_nonneg _) hM
  · unfold base M
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (cosh_pos _).le]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ (hf.2 hy)).trans (le_abs_self _))
      (exp_pos _).le) ?_ (cosh_pos _).le (by positivity)
    rw [cosh_le_cosh,abs_div,abs_mul,abs_of_pos hr',div_le_iff₀ hr']
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  rw [Real.norm_of_nonneg (cosh_pos _).le]
  have cosh_exp (y : ℝ) : cosh y ≤ exp |y| := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (le_abs_self y),exp_le_exp.mpr (neg_le_abs y)]
  refine (cosh_exp _).trans (exp_le_exp.mpr ?_)
  have hz : |z 1| ≤ ‖z‖ := norm_le_pi_norm z 1
  rw [abs_div,abs_mul,abs_of_pos hr']
  calc
    _ ≤ |a*h p*x p| * ‖z‖/(1/2) := by gcongr
    _ = A * ‖z‖ := by unfold A; ring
    _ ≤ A * (1+‖z‖) := by gcongr; linarith

end Expansion

end CLRT.Annulus

