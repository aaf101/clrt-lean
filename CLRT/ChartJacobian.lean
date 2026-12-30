module

public import CLRT.ChartRate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The area factors for the two low-dimensional charts in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

variable {B : ℝ}

def tangent (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  deriv (fun t : ℝ => B • realChart H B (x + t • (Pi.single i 1 : Fin n → ℝ))) 0

/-- Area Jacobian on the sphere of radius B in `sec:fisher`. -/
def jacobian (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (B : ℝ) (x : Fin n → ℝ) :=
  Real.sqrt (Matrix.det (Matrix.of fun i j =>
    colDot (tangent H B x i) (tangent H B x j)))

private theorem commute (H : Vec k ≃ₗᵢ[ℝ] Vec k) {f : ℝ → Fin k → ℝ} {v : Fin k → ℝ}
    (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => rotate H (f t)) (rotate H v) 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  let l := (e.symm.trans H.toContinuousLinearEquiv).trans e
  exact (l.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0:ℝ) h

private theorem formula_one (H : Vec 2 ≃ₗᵢ[ℝ] Vec 2) (x : Fin 1 → ℝ) :
    B • realChart H B x = rotate H ![B*Real.sin (x 0/B),B*Real.cos (x 0/B)] := by
  rw [realChart,scaled,point,lift_re,← rotate_smul]
  apply congrArg (rotate H)
  ext i
  fin_cases i <;> simp [reCol,spin,← Complex.ofReal_div,← Complex.ofReal_sin,← Complex.ofReal_cos]

private theorem formula_two (H : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (x : Fin 2 → ℝ) :
    B • realChart H B x = rotate H ![B*Real.sin (x 0/B),
      B*(Real.cos (x 0/B)*Real.sin (x 1/B)),B*(Real.cos (x 0/B)*Real.cos (x 1/B))] := by
  rw [realChart,scaled,point,lift_re,← rotate_smul]
  apply congrArg (rotate H)
  ext i
  fin_cases i <;> simp [reCol,spin,← Complex.ofReal_div,← Complex.ofReal_sin,← Complex.ofReal_cos,
    ← Complex.ofReal_mul]

  left
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl,Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,Fin.cons_succ,← Complex.ofReal_mul]
  rfl

private theorem reduce (hb : 0 < B) (a : ℝ) : B*(a*B⁻¹) = a := by field_simp

private theorem first (H : Vec 2 ≃ₗᵢ[ℝ] Vec 2) (x : Fin 1 → ℝ) (hb : 0 < B) :
    tangent H B x 0 = rotate H ![Real.cos (x 0/B),-Real.sin (x 0/B)] := by
  unfold tangent
  simp_rw [formula_one]
  apply HasDerivAt.deriv
  apply commute
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (x 0)).div_const B
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [reduce hb,Pi.single_apply] using h.sin.const_mul B
  · simpa [reduce hb,Pi.single_apply] using h.cos.const_mul B

theorem jacobian_one (H : Vec 2 ≃ₗᵢ[ℝ] Vec 2) (x : Fin 1 → ℝ) (hb : 0 < B) :
    jacobian H B x = 1 := by
  rw [jacobian,Matrix.det_fin_one,Matrix.of_apply,first _ _ hb,rotate_dot]
  simp [colDot,Fin.sum_univ_two,← sq,Real.cos_sq_add_sin_sq]

private theorem second₀ (H : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (x : Fin 2 → ℝ) (hb : 0 < B) :
    tangent H B x 0 = rotate H ![Real.cos (x 0/B),-Real.sin (x 0/B)*Real.sin (x 1/B),
      -Real.sin (x 0/B)*Real.cos (x 1/B)] := by
  unfold tangent
  simp_rw [formula_two]
  apply HasDerivAt.deriv
  apply commute
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (x 0)).div_const B
  have he (a b : ℝ) : B * (a * B⁻¹ * b) = a * b := by field_simp
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [reduce hb,Pi.single_apply] using h.sin.const_mul B
  · simpa [he,Pi.single_apply] using (h.cos.mul_const (Real.sin (x 1/B))).const_mul B
  · simpa [he,Pi.single_apply] using (h.cos.mul_const (Real.cos (x 1/B))).const_mul B

private theorem second₁ (H : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (x : Fin 2 → ℝ) (hb : 0 < B) :
    tangent H B x 1 = rotate H ![0,Real.cos (x 0/B)*Real.cos (x 1/B),
      Real.cos (x 0/B)*(-Real.sin (x 1/B))] := by
  unfold tangent
  simp_rw [formula_two]
  apply HasDerivAt.deriv
  apply commute
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (x 1)).div_const B
  have he (a b : ℝ) : B * (a * (b * B⁻¹)) = a * b := by field_simp
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [Pi.single_apply] using hasDerivAt_const (0:ℝ) (B * Real.sin (x 0/B))
  · simpa [he,Pi.single_apply] using (h.sin.const_mul (Real.cos (x 0/B))).const_mul B
  · simpa [he,Pi.single_apply] using (h.cos.const_mul (Real.cos (x 0/B))).const_mul B

/-- `sec:fisher`. The two chart directions are orthogonal with physical
scale factors 1 and |cos(x₀/B)|. -/
theorem jacobian_two (H : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (x : Fin 2 → ℝ) (hb : 0 < B) :
    jacobian H B x = |Real.cos (x 0/B)| := by
  rw [jacobian,Matrix.det_fin_two]
  suffices h : colDot (tangent H B x 0) (tangent H B x 0) = 1 ∧
      colDot (tangent H B x 0) (tangent H B x 1) = 0 ∧
      colDot (tangent H B x 1) (tangent H B x 1) = Real.cos (x 0/B)^2 by
    simp only [Matrix.of_apply,h.1,h.2.1,h.2.2,zero_mul,sub_zero,one_mul,Real.sqrt_sq_eq_abs]
  simp only [second₀ _ _ hb,second₁ _ _ hb,rotate_dot]
  simp [colDot,Fin.sum_univ_three]
  refine ⟨?_,?_,?_⟩
  · linear_combination Real.cos_sq_add_sin_sq (x 0/B) +
      Real.sin (x 0/B)^2 * Real.cos_sq_add_sin_sq (x 1/B)
  · ring
  · linear_combination Real.cos (x 0/B)^2 * Real.cos_sq_add_sin_sq (x 1/B)

theorem jacobian_bounds (H : Vec 3 ≃ₗᵢ[ℝ] Vec 3) (x : Vec 2) (hb : 0 < B)
    (hx : ‖x‖ ≤ B/2) : jacobian H B x.ofLp ∈ Icc (1/2:ℝ) 1 := by
  rw [jacobian_two _ _ hb]
  have ht : |x 0/B| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x 0).trans (by linarith)
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h
  exact ⟨(by linarith [Real.one_sub_sq_div_two_le_cos (x:=x 0/B)] :
    1/2 ≤ Real.cos (x 0/B)).trans (le_abs_self _),Real.abs_cos_le_one _⟩

end CLRT.Chart
