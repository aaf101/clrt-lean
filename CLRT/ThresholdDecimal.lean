module
public import CLRT.RateThreshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Rounding the threshold in `thm:log` and `thm:rates`. -/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Real
namespace CLRT.Conventional

private def P (x : ℝ) := ∑ m ∈ Finset.range 9, (-x^2/2)^m / m.factorial

private theorem uniform_error {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |exp (-x^2/2) - P x| ≤ 1/100000000 := by
  have ht : |-x^2/2| ≤ 1/2 := by
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [hx.1,hx.2]
  refine (Real.exp_bound (by linarith : |-x^2/2| ≤ 1) (by decide : 0 < 9)).trans ?_
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 9
  norm_num [Nat.factorial] at *
  linarith only [hh]

private theorem polynomial : (∫ x in (-1:ℝ)..1, P x) ∈ Icc (1.7112487:ℝ) 1.7112489 := by
  have hf (m : ℕ) : IntervalIntegrable (fun x : ℝ => (-x^2/2)^m / m.factorial)
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have he (m : ℕ) :
      (∫ x in (-1:ℝ)..1, (-x^2/2)^m / m.factorial) =
      ((-(1:ℝ)/2)^m / m.factorial) *
        ((1^(2*m+1) - (-1)^(2*m+1)) / (↑(2*m)+1)) := by
    rw [← integral_pow,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by rw [pow_mul]; ring
  unfold P
  rw [intervalIntegral.integral_finsetSum (fun i _ => hf i)]
  simp_rw [he]
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem estimate :
    (∫ x in (-1:ℝ)..1, exp (-x^2/2)) ∈ Icc (1.7112486:ℝ) 1.711249 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x : ℝ => exp (-x^2/2)-P x) (a:=-1) (b:=1) (C:=1/100000000)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      apply uniform_error
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
      exact Ioc_subset_Icc_self hx)
  have hc : Continuous P := by unfold P; fun_prop
  rw [intervalIntegral.integral_sub
    (show Continuous (fun x : ℝ => exp (-x^2/2)) by fun_prop |>.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),Real.norm_eq_abs,abs_le] at h
  norm_num at h
  constructor <;> linarith [polynomial.1,polynomial.2]

private theorem probability :
    1-alphaZero = (∫ x in (-1:ℝ)..1, exp (-x^2/2))/√(2*π) := by
  have hs : (fun x : ℝ => x^2) ⁻¹' Iic 1 = Icc (-1:ℝ) 1 := by
    ext x
    change x^2 ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1
    rw [← abs_le,← sq_abs x,← one_pow 2,sq_le_sq₀ (abs_nonneg _) zero_le_one,one_pow]
  rw [← alphaZero_chi,chiSqLaw_one,Measure.real_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic,hs,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,integral_const_mul,div_eq_inv_mul]

/-- The threshold in `thm:log` is 0.31731 to five places. -/
theorem threshold_decimal : alphaZero ∈ Ioo (0.317310:ℝ) 0.317311 := by
  have hl : 2.5066282 < √(2*π) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d20])
  have hu : √(2*π) < 2.5066283 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d20])
  have hp : 0 < √(2*π) := by positivity
  have h := (eq_div_iff hp.ne').mp probability
  have hb := estimate
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith [hb.2]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith [hb.1]
end CLRT.Conventional
