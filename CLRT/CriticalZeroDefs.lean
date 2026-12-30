module

public import CLRT.ABCDefs
public import CLRT.TinyAngleTaylor
public import CLRT.OracleMajorant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of the sign mixture at zero angle, used at the
threshold in `sec:rapid`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))}

/-- The quadratic gain from `sec:rapid`, with the factor one half from
the squared-angle coordinate. -/
def edgeGain (ψ φ : Test (Columns k)) (V : Fin k → ℝ) :=
  1/2 * ∫ p, (ψ.reject p - φ.reject p) * ((colDot V p.1)^2 - colSq V) ∂columnsLaw 0 V

theorem cosh_lower_sq (y : ℝ) : y^2/2 ≤ Real.cosh y - 1 := by
  have h := Real.self_le_sinh_iff.mpr (abs_nonneg (y/2))
  rw [← Real.abs_sinh] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at he
  have hz := Real.cosh_two_mul (y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cosh_sq'] at hz
  nlinarith

theorem cosh_upper_sq (y : ℝ) :
    Real.cosh y - 1 ≤ y^2/2 * Real.cosh y := by
  have h := Real.add_one_le_exp (-(y^2/2))
  rw [Real.exp_neg] at h
  have hi := one_div_le_one_div_of_le (Real.cosh_pos y) (Real.cosh_le_exp_half_sq y)
  rw [one_div] at hi
  have he := (le_div_iff₀ (Real.cosh_pos y)).mp (h.trans hi)
  nlinarith

theorem cosh_zero_quot {f : ℝ → ℝ} {m : ℝ}
    (hz : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hm : Tendsto (fun x => (f x)^2/x) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun x => (Real.cosh (f x)-1)/x) (𝓝[>] 0) (𝓝 (m/2)) := by
  have hc : Tendsto (fun x => Real.cosh (f x)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def,Real.cosh_zero] using
      (Real.continuous_cosh.tendsto _).comp hz
  have hl := hm.div_const 2
  have hu := hl.mul hc
  rw [mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (cosh_lower_sq _) (le_of_lt hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_right_comm ((f x)^2),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (cosh_upper_sq _) (le_of_lt hx)

/-- Derivative of the boundary loss in `eq:ABC` at angle zero. -/
def edgeLoss (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (t : ℝ) (p : Columns (n+2)) :=
  Real.exp (t * colSq p.2/2) * (t/2) * (1+t*colSq p.2) *
    |ψ.reject p-(clrtLevel n hα).1.reject p| * |yBound n α p-yStat p|

/-- Derivative of the boundary-to-reference term in `eq:ABC` at angle zero. -/
def edgeBoundary (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (t : ℝ) (p : Columns (n+2)) :=
  Real.exp (t * colSq p.2/2) * (t/2) * (ψ.reject p-(clrtLevel n hα).1.reject p) *
    (dStat p + (1+t*colSq p.2)*(yBound n α p - yRef n α p))

end CLRT.ABC
