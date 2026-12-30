module

public import CLRT.ABCPhaseBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative with respect to the parallel coordinate in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.ABC

variable {q y Y d v : ℝ}

private theorem sinh_integral (k : ℂ) :
    Complex.sinh k = (∫ t in (0:ℝ)..1, Complex.cosh (k*t)) * k := by
  have h (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => Complex.sinh (k*x)) (Complex.cosh (k*t)*k) t := by
    simpa only [mul_one] using
      ((hasDerivAt_id' (t:ℂ)).const_mul k).csinh.comp_ofReal
  have hc : Continuous (fun t : ℝ => Complex.cosh (k*t)*k) :=
    (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const
  simpa only [intervalIntegral.integral_mul_const, Complex.ofReal_one,
    Complex.ofReal_zero, mul_one, mul_zero, Complex.sinh_zero, sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable 0 1)).symm

private theorem cosh_sqrt_deriv (l : ℂ) {a : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => Complex.cosh (l*↑(Real.sqrt (a*u))))
      ((a:ℂ)*l^2/2 * ∫ x in (0:ℝ)..1, Complex.cosh (l*↑(Real.sqrt (a*y))*x)) y := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
    exact hasDerivAt_const _ _
  have hp := mul_pos ha hy
  have h := (Complex.hasDerivAt_cosh _).scomp y
    ((((hasDerivAt_id' y).const_mul a).sqrt hp.ne').ofReal_comp.const_mul l)
  rw [smul_eq_mul, sinh_integral, mul_one] at h
  convert h using 1
  · rfl
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  field_simp

private theorem center_deriv (l : ℂ) (q y d v : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (l*↑(((1-v)*q+v*(u+d))/2)))
      (Complex.exp (l*↑(((1-v)*q+v*(y+d))/2))*(l*(v/2))) y := by
  have h := ((((((hasDerivAt_id' y).add_const d).const_mul v).const_add ((1-v)*q)).div_const
    2).ofReal_comp.const_mul l).cexp
  simpa only [mul_one, Complex.ofReal_div, Complex.ofReal_ofNat] using h

/-- `eq:ABC`. A positive shift in y differentiates the two signs of
the kernel into the endpoint and the average over intermediate phases. -/
theorem J_hasDerivAt (l : ℂ) (hq : 0 ≤ q) (hy : 0 < y) (d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => J l q u d v) (slope l q y d v) y := by
  have ha := mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr hv.2)) hq
  have h := (center_deriv l q y d v).fun_mul (cosh_sqrt_deriv l ha hy)
  unfold slope J
  simp_rw [symmPhase_eq, intervalIntegral.integral_const_mul]
  convert h using 1
  push_cast
  ring

theorem J_continuous (l : ℂ) (q d v : ℝ) : Continuous (fun y => J l q y d v) := by
  unfold J
  exact Continuous.mul (by fun_prop) (Complex.continuous_cosh.comp (by fun_prop))

theorem slope_continuous (l : ℂ) (q d v : ℝ) : Continuous (fun y => slope l q y d v) := by
  have h : Continuous (Function.uncurry (fun y x => symmPhase l q y d v x)) := by
    unfold Function.uncurry symmPhase phase
    fun_prop
  have hi := continuous_parametric_integral_of_continuous (μ := volume) h
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hi
  exact continuous_const.mul ((continuous_const.mul (J_continuous l q d v)).add
    (continuous_const.mul hi))

/-- At y = 0 the same derivative formula holds from the right,
including when the hyperbolic cosine has zero argument. -/
theorem J_hasDerivAt_zero (l : ℂ) (hq : 0 ≤ q) (d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => J l q u d v) (slope l q 0 d v) (Ici 0) 0 := by
  have h (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) := J_hasDerivAt l hq (y := x) hx d hv
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0:ℝ))
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (J_continuous l q d v).continuousWithinAt self_mem_nhdsWithin
  refine (slope_continuous l q d v).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h x hx).deriv.symm

private theorem J_sub_ordered (l : ℂ) (hq : 0 ≤ q) (hY : 0 ≤ Y) (hy : Y ≤ y)
    (d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    J l q y d v - J l q Y d v = ∫ u in Y..y, slope l q u d v := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    (J_continuous l q d v).continuousOn (fun u hu => J_hasDerivAt l hq (hY.trans_lt hu.1) d hv)
    ((slope_continuous l q d v).intervalIntegrable _ _)).symm

/-- `eq:ABC`. The change in J is the oriented integral of the slope,
with no restriction on which nonnegative endpoint is larger. -/
theorem J_sub (l : ℂ) (hq : 0 ≤ q) (hY : 0 ≤ Y) (hy : 0 ≤ y)
    (d : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    J l q y d v - J l q Y d v = ∫ u in Y..y, slope l q u d v := by
  rcases le_total Y y with h|h
  · exact J_sub_ordered l hq hY h d hv
  · rw [← neg_sub, J_sub_ordered l hq hy h d hv, intervalIntegral.integral_symm, neg_neg]

end CLRT.ABC
