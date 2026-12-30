module

public import CLRT.PlugRawDefs
public import CLRT.Whitening
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}

open Raw (columnMatrix)

private theorem signs {x : ℝ} (hx : x ≠ 0) :
    ∃ s : ℝ, s^2 = 1 ∧ 0 < x*s := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨-1,by norm_num,by simpa using neg_pos.mpr h⟩
  · exact ⟨1,by norm_num,by simpa using h⟩

/-- The whitening map may always be taken with positive diagonal
coefficients in the coordinates (Y₁ − β₀ Y₂,Y₂). -/
theorem positive_whitening (Ω : Raw.Cov) (hΩ : Ω.PosDef) (β₀ : ℝ) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ 0 < C.r₁ ∧ 0 < C.r₂ ∧
      (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 := by
  obtain ⟨C,hc,hC⟩ := Raw.whitening Ω hΩ β₀
  obtain ⟨s,hs,h₁⟩ := signs C.hr₁
  obtain ⟨t,ht,h₂⟩ := signs C.hr₂
  let D : Coordinates := ⟨C.β₀,C.r₁*s,C.r₂*t,C.r₃*t,h₁.ne',h₂.ne'⟩
  let Q : Raw.Cov := diagonal ![s,t]
  have hQ : Qᵀ * Q = 1 := by
    have hs' := sq s ▸ hs
    have ht' := sq t ▸ ht
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q,Matrix.mul_apply,Matrix.diagonal,hs',ht']
  have he : columnMatrix D = columnMatrix C * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q,D,columnMatrix,Matrix.mul_apply,Matrix.diagonal] <;> ring
  refine ⟨D,hc,h₁,h₂,?_⟩
  rw [he,transpose_mul,← Matrix.mul_assoc _ (columnMatrix C) Q,Matrix.mul_assoc Qᵀ _ Ω,
    Matrix.mul_assoc Qᵀ _ (columnMatrix C),hC,Matrix.mul_one,hQ]

/-- Conversely every valid triangular standardization gives an allowed
positive-definite covariance. -/
theorem covariance_of (C : Coordinates) :
    ∃ Ω : {Ω : Raw.Cov // Ω.PosDef}, (columnMatrix C)ᵀ * Ω.1 * columnMatrix C = 1 := by
  let A := columnMatrix C
  have hu : IsUnit A.det := Raw.columnMatrix_unit C
  have hi : IsUnit A⁻¹ := isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det A).mpr hu)
  have hp : (A⁻¹ᵀ * A⁻¹).PosDef := by
    simpa using PosDef.conjTranspose_mul_self A⁻¹ (mulVec_injective_of_isUnit hi)
  refine ⟨⟨_,hp⟩,?_⟩
  change Aᵀ * (A⁻¹ᵀ * A⁻¹) * A = 1
  rw [← Matrix.mul_assoc,← transpose_mul,nonsing_inv_mul _ hu,transpose_one,
    Matrix.one_mul,nonsing_inv_mul _ hu]

instance (Z : Matrix (Fin N) (Fin k) ℝ) (p : Param k) : IsProbabilityMeasure (law Z p) := by
  obtain ⟨C,_,hC⟩ := Raw.whitening p.2.2.1 p.2.2.2 0
  rw [law,Raw.samplingLaw_eq _ p.2.2.2 C hC]
  infer_instance

theorem upper_inv (hx : x ≠ 0) (hy : y ≠ 0) (z : ℝ) (p : Columns N) :
    upper x⁻¹ (-z/(x*y)) y⁻¹ (upper x z y p) = p := by
  apply Prod.ext
  · exact inv_smul_smul₀ hx _
  · funext i
    simp only [upper,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring

theorem upper_B (C : Coordinates) (p : Columns N) :
    Raw.B C N p = upper C.r₁ C.r₃ C.r₂ (center C.β₀ N p) := by
  rw [center_apply]
  simp only [Raw.B,upper,add_comm]
  rfl

theorem upper_blocks (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m)) (x z y : ℝ) (p : Columns (k+m)) :
    Raw.blocks H (upper x z y p) = action x z y (Raw.blocks H p) := by
  simp only [Raw.blocks_apply,action,upper,Raw.splitColumn_apply,Raw.split_apply,
    rotate_add,rotate_smul]
  rfl

theorem inverse_action (C : Coordinates) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (p : Columns (k+m)) :
    adapt C.β₀ H p =
      action C.r₁⁻¹ (-C.r₃/(C.r₁*C.r₂)) C.r₂⁻¹ (Raw.observe C H p) := by
  rw [adapt,MeasurableEquiv.trans_apply,Raw.observe,MeasurableEquiv.trans_apply,
    ← upper_blocks,upper_B,upper_inv C.hr₁ C.hr₂]

end CLRT.PlugRaw

