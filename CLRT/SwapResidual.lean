module

public import CLRT.OracleAngularLimitDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Swap
open Conditional (gaussian)
open Oracle (perp perp_mem perp_shift)
variable {k : ℕ}

/-- `sec:logproof`. Remove the component along the unit vector v. -/
def residual (v m : Fin k → ℝ) := m - (colDot v m) • v

/-- `sec:logproof`. The remaining mean has squared length perp v m. -/
theorem residual_sq (v m : Fin k → ℝ) (hv : colSq v = 1) :
    colSq (residual v m) = perp v m := by
  have he : colDot m v = colDot v m := by simp [colDot,mul_comm]
  have h := projection_sq m v (by rw [hv]; exact zero_lt_one)
  rw [hv,he,div_one,div_one] at h
  exact h

private theorem colDot_residual (v m t : Fin k → ℝ) :
    colDot m (residual v t) = colDot m t - colDot v t * colDot m v := by
  simp only [residual,colDot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  apply congrArg (_ - ·)
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem residual_orthogonal (v m : Fin k → ℝ) (hv : colSq v = 1) :
    colDot (residual v m) v = 0 := by
  have he : colDot (residual v m) v = colDot v (residual v m) := by simp [colDot,mul_comm]
  have hd : colDot v v = 1 := by simpa [colDot,colSq,pow_two] using hv
  rw [he,colDot_residual,hd,mul_one,sub_self]

/-- `sec:logproof`. On the strip with residual length at most √2,
the perpendicular likelihood exponent is bounded independently of
the component of the observation along v. -/
theorem residual_bound (v m t : Fin k → ℝ) (hv : colSq v = 1) (ht : perp v t ≤ 2) :
    |colDot (residual v m) t| ≤ 2 * Real.sqrt (colSq m) := by
  have hh : (colDot (residual v m) (residual v t))^2 ≤
      colSq (residual v m) * colSq (residual v t) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (residual v m) (residual v t)
  rw [colDot_residual,residual_orthogonal v m hv,mul_zero,sub_zero,
    residual_sq v m hv,residual_sq v t hv] at hh
  have h₁ := perp_mem v m hv
  have h₂ := perp_mem v t hv
  have hm : 0 ≤ colSq m := h₁.1.trans h₁.2
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hm]
  refine hh.trans ?_
  have hu := mul_le_mul h₁.2 ht h₂.1 hm
  linarith only [hu,hm]

/-- `sec:logproof`. Removing the component of the mean parallel to v
does not affect the law of the squared residual. -/
theorem residual_map (v m : Fin k → ℝ) (hv : colSq v = 1) :
    (gaussian m).map (perp v) = (gaussian (residual v m)).map (perp v) := by
  have hp : Measurable (perp v) := by unfold perp colSq colDot; fun_prop
  rw [← shifted_gaussian m,← shifted_gaussian (residual v m),
    Measure.map_map hp (by fun_prop),Measure.map_map hp (by fun_prop)]
  apply congrArg (fun f => (gaussian 0).map f)
  funext t
  have he : m + t = colDot v m • v + (residual v m + t) := by
    rw [residual,← add_assoc,add_sub_cancel]
  simp only [Function.comp_apply,he,perp_shift v _ _ hv]

/-- `sec:logproof`. Gaussian change of measure on the residual strip
retains the negative quadratic in the perpendicular mean. -/
theorem residual_prob (v m : Fin k → ℝ) (hv : colSq v = 1) :
    ((gaussian m).map (perp v)).real (Icc 1 2) ≤
      Real.exp (-perp v m / 2 + 2 * Real.sqrt (colSq m)) := by
  let A := perp v ⁻¹' Icc 1 2
  let B := 2 * Real.sqrt (colSq m)
  have hp : Measurable (perp v) := by unfold perp colSq colDot; fun_prop
  have hm : MeasurableSet A := hp measurableSet_Icc
  have hh : Measurable (A.indicator (1 : (Fin k → ℝ) → ℝ)) := measurable_one.indicator hm
  rw [residual_map v m hv,measureReal_def,Measure.map_apply hp measurableSet_Icc,
    ← measureReal_def,← integral_indicator_one hm,column_tilt (residual v m) hh,
    residual_sq v m hv,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hi : Integrable (fun t => A.indicator (1 : (Fin k → ℝ) → ℝ) t *
      Real.exp (colDot (residual v m) t)) (gaussian 0) := by
    apply ((integrable_exp_dot (residual v m)).indicator hm).congr
    exact ae_of_all _ fun t => by by_cases h : t ∈ A <;> simp [h]
  have hl (t : Fin k → ℝ) :
      A.indicator (1 : (Fin k → ℝ) → ℝ) t * Real.exp (colDot (residual v m) t) ≤
        Real.exp B := by
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht,Pi.one_apply,one_mul,Real.exp_le_exp]
      exact (le_abs_self _).trans (residual_bound v m t hv ht.2)
    · rw [indicator_of_notMem ht,zero_mul]
      exact (Real.exp_pos _).le
  simpa only [integral_const,probReal_univ,one_smul,B] using
    integral_mono hi (integrable_const (Real.exp B)) hl

end CLRT.Swap
