module
public import CLRT.AngularMixture
import all CLRT.AngularMixtureGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Second moment for the shift of the first column in `sec:logproof`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CLRT.AngularMixture
open Conditional (gaussian)
variable {k : ℕ} {v : ℝ}

private theorem linear_exp (V : Fin k → ℝ) (a : ℝ) :
    Integrable (fun S => exp (a*colDot V S)) (gaussian 0) ∧
      (∫ S, exp (a*colDot V S) ∂gaussian 0) = exp (a^2*Q V) := by
  have h := column_tilt (a • V) (f := fun _ => (1:ℝ)) measurable_const
  simp only [colSq_smul,dot_smul,integral_const,probReal_univ,one_smul,one_mul,neg_div,exp_neg] at h
  rw [inv_mul_eq_div] at h
  refine ⟨by simpa only [dot_smul] using integrable_exp_dot (a • V),?_⟩
  rw [(div_eq_one_iff_eq (exp_pos _).ne').mp h.symm,Q,mul_div_assoc]

private theorem linear_cosh (V : Fin k → ℝ) (a : ℝ) :
    Integrable (fun S => cosh (a*colDot V S)) (gaussian 0) ∧
      (∫ S, cosh (a*colDot V S) ∂gaussian 0) = exp (a^2*Q V) := by
  obtain ⟨hi,h⟩ := linear_exp V a
  obtain ⟨hj,g⟩ := linear_exp V (-a)
  simp_rw [cosh_eq,← neg_mul]
  refine ⟨(hi.add hj).div_const _,?_⟩
  rw [integral_div,integral_add hi hj,h,g,neg_sq]
  ring


/-- First-column likelihood relative to the zero mean, in `eq:ABC`. -/
def columnRatio (V : Fin k → ℝ) (v : ℝ) (S : Fin k → ℝ) :=
  exp (-(v*Q V))*cosh (√v*colDot V S)

private theorem normalized (V : Fin k → ℝ) (hv : 0 ≤ v) :
    Integrable (columnRatio V v) (gaussian 0) ∧
    (∫ S, columnRatio V v S ∂gaussian 0) = 1 := by
  obtain ⟨hi,h⟩ := linear_cosh V √v
  refine ⟨hi.const_mul _,?_⟩
  unfold columnRatio
  rw [integral_const_mul,h,sq_sqrt hv,← exp_add,neg_add_cancel,exp_zero]

private theorem square (V : Fin k → ℝ) (hv : 0 ≤ v) :
    Integrable (fun S => columnRatio V v S ^ 2) (gaussian 0) ∧
      (∫ S, columnRatio V v S ^ 2 ∂gaussian 0) = cosh (2*v*Q V) := by
  obtain ⟨hi,h⟩ := linear_cosh V (2*√v)
  have he (S : Fin k → ℝ) :
      columnRatio V v S ^ 2 =
        exp (-(2*v*Q V)) * ((cosh (2*√v*colDot V S) + 1)/2) := by
    rw [columnRatio,mul_pow,sq (exp _),←exp_add,show -(v*Q V) + -(v*Q V) = -(2*v*Q V)
      by ring,mul_assoc 2 (√v),cosh_two_mul,cosh_sq]
    ring
  simp_rw [he]
  refine ⟨((hi.add (integrable_const (1:ℝ))).div_const _).const_mul _,?_⟩
  rw [integral_const_mul,integral_div,integral_add hi (integrable_const _),
    h,mul_pow,sq_sqrt hv,integral_const,probReal_univ,one_smul,←mul_div_assoc,mul_add,
    ←exp_add,show -(2*v*Q V) + 2^2*v*Q V = 2*v*Q V by ring,mul_one,cosh_eq (2*v*Q V)]


/-- The exact mean-square identity for the angular comparison at zero,
`sec:logproof`, just before `eq:ABC`. -/
theorem squared_change (V : Fin k → ℝ) (hv : 0 ≤ v) :
    Integrable (fun S => (columnRatio V v S - 1)^2) (gaussian 0) ∧
    (∫ S, (columnRatio V v S - 1)^2 ∂gaussian 0) = cosh (2*v*Q V) - 1 := by
  obtain ⟨hi,h⟩ := normalized V hv
  obtain ⟨hj,g⟩ := square V hv
  simp_rw [sub_sq,mul_one,one_pow]
  refine ⟨(hj.sub' (hi.const_mul 2)).add (integrable_const _),?_⟩
  rw [integral_add (hj.sub' (hi.const_mul 2)) (integrable_const _),
    integral_sub hj (hi.const_mul 2),integral_const_mul,h,g,integral_const,
    probReal_univ,one_smul]
  ring

/-- The corresponding L¹ estimate in `sec:logproof`. The pointwise lower
bound on the likelihood also gives the explicit constant two. -/
theorem absolute_change (V : Fin k → ℝ) (hv : 0 ≤ v) :
    (∫ S, |columnRatio V v S - 1| ∂gaussian 0) ≤ 2*min (v*Q V) 1 := by
  obtain ⟨hi,h⟩ := normalized V hv
  let d := min (v*Q V) 1
  have hd : 0 ≤ d := le_min (mul_nonneg hv
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)) zero_le_one
  have he : 1-d ≤ exp (-(v*Q V)) := by
    unfold d
    rcases le_total (v*Q V) 1 with ha | ha
    · rw [min_eq_left ha]
      linarith only [Real.add_one_le_exp (-(v*Q V))]
    rw [min_eq_right ha,sub_self]
    exact (exp_pos _).le
  have hh := integral_mono (hi.sub' (integrable_const (1:ℝ))).abs
    ((hi.sub' (integrable_const (1:ℝ))).add (integrable_const (2*d))) (fun S => by
      have hlo : 1-d ≤ columnRatio V v S :=
        he.trans (le_mul_of_one_le_right (exp_pos _).le (one_le_cosh _))
      simp only [Pi.add_apply]
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi.sub' (integrable_const _)) (integrable_const _),
    integral_sub hi (integrable_const _),h,integral_const,integral_const,probReal_univ,
    one_smul,one_smul,sub_self,zero_add] at hh
  exact hh

end CLRT.AngularMixture
