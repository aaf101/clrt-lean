module

public import CLRT.WhiteningMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Matrix
open scoped MatrixOrder
namespace CLRT.Raw

variable {Ω : Matrix (Fin 2) (Fin 2) ℝ}

private theorem root_unit (hΩ : Ω.PosDef) : IsUnit (CFC.sqrt Ω).det := by
  have hd := hΩ.det_pos
  have h := congrArg det (CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg)
  rw [det_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_iff_ne_zero.mpr (h.trans_ne hd.ne'))

private theorem root_whitens (hΩ : Ω.PosDef) :
    ((CFC.sqrt Ω)⁻¹)ᵀ * Ω * (CFC.sqrt Ω)⁻¹ = 1 := by
  have hs : (CFC.sqrt Ω).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have ht : (CFC.sqrt Ω)ᵀ = CFC.sqrt Ω := by simpa [IsHermitian] using hs.1
  have hr := CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg
  have hu := root_unit hΩ
  rw [transpose_nonsing_inv,ht]
  calc
    _ = (CFC.sqrt Ω)⁻¹ * (CFC.sqrt Ω * CFC.sqrt Ω) * (CFC.sqrt Ω)⁻¹ := by rw [hr]
    _ = 1 := by rw [nonsing_inv_mul_cancel_left _ _ hu,mul_nonsing_inv _ hu]

/-- Rotate a nonzero row to the second coordinate, preserving lengths. -/
private theorem align_row (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧ (x ᵥ* O) 0 = 0 := by
  have hp : 0 < x 0^2+x 1^2 := by
    by_contra! h
    apply hx
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  let r := Real.sqrt (x 0^2+x 1^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have he : r^2 = x 0^2+x 1^2 := Real.sq_sqrt hp.le
  refine ⟨!![x 1/r,x 0/r; -(x 0/r),x 1/r],?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> linarith
  · simp [vecMul,dotProduct,Fin.sum_univ_two]
    ring


/-- The actual factorization B = Ω^(-1/2) O of Section 2.1,
`eq:experiment`. The orthogonal factor sends the whitened null row
to the second coordinate. Neither triangularity nor a diagonal
covariance is imposed on Ω. -/
theorem whitening_factor (Ω : Matrix (Fin 2) (Fin 2) ℝ) (hΩ : Ω.PosDef) (β₀ : ℝ) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 ∧
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        columnMatrix C = (CFC.sqrt Ω)⁻¹ * O ∧
        ![β₀,(1:ℝ)] ᵥ* (CFC.sqrt Ω)⁻¹ ᵥ* O = ![0,C.r₂] := by
  let P := (CFC.sqrt Ω)⁻¹
  have hp : ![β₀,(1:ℝ)] ᵥ* P ≠ 0 := by
    intro h
    have hh := congrArg (fun v => v ᵥ* CFC.sqrt Ω) h
    simp only [P,vecMul_vecMul,nonsing_inv_mul _ (root_unit hΩ),vecMul_one,zero_vecMul] at hh
    have he := congrFun hh 1
    simp at he
  obtain ⟨O,ho,ha⟩ := align_row _ hp
  have hW : (P*O)ᵀ * Ω * (P*O) = 1 := by
    rw [transpose_mul, ← Matrix.mul_assoc _ P O,Matrix.mul_assoc Oᵀ Pᵀ Ω,
      Matrix.mul_assoc Oᵀ _ P]
    rw [show Pᵀ * Ω * P = 1 from root_whitens hΩ,Matrix.mul_one,ho]
  rw [vecMul_vecMul] at ha
  obtain ⟨C,hc,hB⟩ := aligned_coordinates β₀ (isUnit_det_of_left_inverse hW) ha
  refine ⟨C,hc,by rw [hB,hW],O,ho,hB,?_⟩
  rw [vecMul_vecMul,← hB,columnMatrix_signal,hc,sub_self,mul_zero,mul_zero,add_zero]

/-- Existence of valid whitening coordinates in `eq:experiment` for
every positive definite covariance matrix and null coefficient. -/
theorem whitening (Ω : Matrix (Fin 2) (Fin 2) ℝ) (hΩ : Ω.PosDef) (β₀ : ℝ) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 := by
  obtain ⟨C,hc,hB,_⟩ := whitening_factor Ω hΩ β₀
  exact ⟨C,hc,hB⟩

end CLRT.Raw

