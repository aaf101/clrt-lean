module

public import CLRT.RawLaw
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Matrix
namespace CLRT.Raw

variable {N : ℕ}

/-- Matrix of the column transformation in `eq:experiment`. -/
def columnMatrix (C : Coordinates) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![C.r₁, C.r₃; -C.β₀*C.r₁, C.r₂-C.β₀*C.r₃]

theorem columnMatrix_det (C : Coordinates) : (columnMatrix C).det = C.r₁*C.r₂ := by
  simp only [columnMatrix,det_fin_two,of_apply,cons_val_zero,cons_val_one]
  ring

theorem columnMatrix_unit (C : Coordinates) : IsUnit (columnMatrix C).det := by
  rw [columnMatrix_det]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero C.hr₁ C.hr₂)

/-- Row-by-row agreement of B with right multiplication in `eq:experiment`. -/
theorem B_row (C : Coordinates) (Y : Columns N) (i : Fin N) :
    ![(B C N Y).1 i, (B C N Y).2 i] = ![Y.1 i, Y.2 i] ᵥ* columnMatrix C := by
  funext j
  fin_cases j <;> simp [B,columnMatrix,vecMul,dotProduct,Fin.sum_univ_two] <;> ring

/-- Applying the inverse right factor recovers the unwhitened observations. -/
theorem B_symm_row (C : Coordinates) (U : Columns N) (i : Fin N) :
    ![((B C N).symm U).1 i, ((B C N).symm U).2 i] =
      ![U.1 i, U.2 i] ᵥ* (columnMatrix C)⁻¹ := by
  have h := B_row C ((B C N).symm U) i
  rw [MeasurableEquiv.apply_symm_apply] at h
  rw [h,vecMul_vecMul,mul_nonsing_inv _ (columnMatrix_unit C),vecMul_one]

theorem columnMatrix_signal (C : Coordinates) (β : ℝ) :
    ![β,(1:ℝ)] ᵥ* columnMatrix C = ![C.r₁ * (β-C.β₀), C.r₂+C.r₃ * (β-C.β₀)] := by
  funext j
  fin_cases j <;> simp [columnMatrix,vecMul,dotProduct,Fin.sum_univ_two] <;> ring


variable {Ω A : Matrix (Fin 2) (Fin 2) ℝ}

/-- The row covariance induced by unwhitening independent unit shocks
is exactly Ω, as required for `eq:experiment`. -/
theorem unwhiten_covariance (hA : Aᵀ * Ω * A = 1) : A⁻¹ᵀ * A⁻¹ = Ω := by
  have hu := isUnit_det_of_left_inverse hA
  rw [transpose_nonsing_inv,inv_eq_left_inv hA,nonsing_inv_mul_cancel_left _ _ (by
    rw [det_transpose];exact hu)]

theorem whitening_precision (hA : Aᵀ * Ω * A = 1) : Ω⁻¹ = A * Aᵀ := by
  apply inv_eq_left_inv
  rw [Matrix.mul_assoc,← inv_eq_left_inv hA,mul_nonsing_inv _ (isUnit_det_of_left_inverse hA)]

/-- Squared joint signal length in the structural coordinates of `eq:experiment`. -/
theorem whitening_signal (C : Coordinates)
    (hA : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1) (β r : ℝ) :
    (C.a β r)^2 + (C.b β r)^2 =
      r^2 * (![β,(1:ℝ)] ᵥ* Ω⁻¹ ⬝ᵥ ![β,(1:ℝ)]) := by
  rw [whitening_precision hA,← vecMul_vecMul,← dotProduct_mulVec,mulVec_transpose,columnMatrix_signal]
  simp [Coordinates.a,Coordinates.b,dotProduct,Fin.sum_univ_two]
  ring


/-- Every invertible matrix sending the null row to the second axis
has the coefficient representation in `eq:experiment`. -/
theorem aligned_coordinates (β₀ : ℝ) (hu : IsUnit A.det)
    (ha : (![β₀,(1:ℝ)] ᵥ* A) 0 = 0) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ columnMatrix C = A := by
  simp [vecMul,dotProduct,Fin.sum_univ_two] at ha
  have he : A 1 0 = -β₀ * A 0 0 := by linarith
  have hd : A 0 0 * (A 1 1+β₀*A 0 1) ≠ 0 := by
    have h : A.det = A 0 0 * (A 1 1+β₀*A 0 1) := by rw [det_fin_two,he];ring
    exact h.symm.trans_ne hu.ne_zero
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hd
  refine ⟨⟨β₀,A 0 0,A 1 1+β₀*A 0 1,A 0 1,h₁,h₂⟩,rfl,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columnMatrix,he]

end CLRT.Raw

