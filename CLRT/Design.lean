module

public import CLRT.Shift
public import Mathlib.Analysis.Matrix.Order

/-!
# Row coordinates for the known-covariance experiment

In `eq:experiment` the instrument matrix Z has full column rank.
We use the positive square root of Zᵀ Z itself, and complete the
projection to an orthogonal change of all observation coordinates.
-/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped MatrixOrder

namespace CLRT.Raw
variable {k l N : ℕ}

def designRoot (Z : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  CFC.sqrt (Zᵀ * Z)

private theorem gram_nonneg (Z : Matrix (Fin N) (Fin k) ℝ) : 0 ≤ Zᵀ * Z := by
  simpa using (posSemidef_conjTranspose_mul_self Z).nonneg

theorem designRoot_symm (Z : Matrix (Fin N) (Fin k) ℝ) : (designRoot Z)ᵀ = designRoot Z := by
  have h : (designRoot Z).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  simpa [IsHermitian] using h.1

theorem designRoot_sq (Z : Matrix (Fin N) (Fin k) ℝ) :
    designRoot Z * designRoot Z = Zᵀ * Z := CFC.sqrt_mul_sqrt_self _ (gram_nonneg Z)

private theorem dot_gram (Z : Matrix (Fin N) (Fin k) ℝ) (x y : Fin k → ℝ) :
    (Z *ᵥ x) ⬝ᵥ (Z *ᵥ y) = x ⬝ᵥ ((Zᵀ * Z) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x,vecMul_transpose]

private theorem root_dot (Z : Matrix (Fin N) (Fin k) ℝ) (x y : Fin k → ℝ) :
    (designRoot Z *ᵥ x) ⬝ᵥ (designRoot Z *ᵥ y) = (Z *ᵥ x) ⬝ᵥ (Z *ᵥ y) := by
  rw [dot_gram,dot_gram Z,designRoot_symm,designRoot_sq]


theorem designRoot_inj {Z : Matrix (Fin N) (Fin k) ℝ} (hz : Function.Injective Z.mulVec) :
    Function.Injective (designRoot Z).mulVec := by
  intro x y h
  have hxy : designRoot Z *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
  have he := (root_dot Z (x-y) (x-y)).symm
  rw [hxy,zero_dotProduct] at he
  apply hz
  exact sub_eq_zero.mp ((mulVec_sub Z x y).symm.trans (dotProduct_self_eq_zero.mp he))

def designEquiv (Z : Matrix (Fin N) (Fin k) ℝ) (hz : Function.Injective Z.mulVec) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  LinearEquiv.ofBijective (designRoot Z).mulVecLin
    ⟨designRoot_inj hz,LinearMap.surjective_of_injective (designRoot_inj hz)⟩

private def padding (k l : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+l) → ℝ) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' a x := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private def lifted (Z : Matrix (Fin N) (Fin k) ℝ) : (Fin k → ℝ) →ₗ[ℝ] Vec N :=
  ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap).comp Z.mulVecLin

private theorem padded_norm (Z : Matrix (Fin N) (Fin k) ℝ) (x : Fin k → ℝ) (l : ℕ) :
    ‖(toLp 2 (padding k l (designRoot Z *ᵥ x)) : Vec (k+l))‖ = ‖lifted Z x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_add]
  change (∑ i : Fin k, ‖Fin.append (designRoot Z *ᵥ x) (0 : Fin l → ℝ) (Fin.castAdd l i)‖^2)
    + (∑ i : Fin l, ‖Fin.append (designRoot Z *ᵥ x) (0 : Fin l → ℝ) (Fin.natAdd k i)‖^2)
    = ∑ i, ‖(Z *ᵥ x) i‖^2
  simpa [Fin.append_left,Fin.append_right,Real.norm_eq_abs,sq_abs,sq,dotProduct] using root_dot Z x x

/-- The orthogonal completion in `eq:experiment`. The leading rows
carry (ZᵀZ)^(1/2)π, and all remaining rows have mean zero. -/
theorem row_rotation {k l : ℕ} (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec) :
    ∃ H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l), ∀ x,
      rotate H (Z *ᵥ x) = Fin.append (designEquiv Z hz x) 0 := by
  have hi : Function.Injective (lifted Z) := by
    intro x y h
    exact hz (congrArg ofLp h)
  let e := LinearEquiv.ofInjective (lifted Z) hi
  let P := (WithLp.linearEquiv 2 ℝ (Fin (k+l) → ℝ)).symm.toLinearMap
  let T := (P.comp (padding k l)).comp ((designRoot Z).mulVecLin.comp e.symm.toLinearMap)
  have hn : ∀ x, ‖T x‖ = ‖x‖ := by
    intro p
    obtain ⟨x,rfl⟩ := e.surjective p
    change ‖(toLp 2 (padding k l (designRoot Z *ᵥ e.symm (e x))) : Vec (k+l))‖ =
      ‖lifted Z x‖
    rw [e.symm_apply_apply,padded_norm]
  let U : (lifted Z).range →ₗᵢ[ℝ] Vec (k+l) := ⟨T,hn⟩
  refine ⟨U.extend.toLinearIsometryEquiv rfl,?_⟩
  intro x
  change (U.extend (↑(e x) : Vec (k+l))).ofLp = _
  rw [U.extend_apply]
  change Fin.append (designRoot Z *ᵥ e.symm (e x)) (0 : Fin l → ℝ) = _
  rw [e.symm_apply_apply]
  rfl


/-- The leading k entries of any such rotation are exactly the matrix
statistic (ZᵀZ)^(-1/2) Zᵀ in `eq:experiment`. -/
theorem row_statistic {Z : Matrix (Fin (k+l)) (Fin k) ℝ}
    (hz : Function.Injective Z.mulVec) {H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)}
    (hh : ∀ x, rotate H (Z *ᵥ x) = Fin.append (designEquiv Z hz x) 0)
    (y : Fin (k+l) → ℝ) :
    (fun i => rotate H y (Fin.castAdd l i)) = (designRoot Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) := by
  let v := fun i => rotate H y (Fin.castAdd l i)
  have he : designRoot Z *ᵥ v = Zᵀ *ᵥ y := by
    apply dotProduct_eq
    intro x
    have ht := rotate_dot H y (Z *ᵥ x)
    rw [hh] at ht
    change rotate H y ⬝ᵥ Fin.append (designRoot Z *ᵥ x) (0 : Fin l → ℝ) = y ⬝ᵥ (Z *ᵥ x) at ht
    rw [← designRoot_symm Z,mulVec_transpose,mulVec_transpose,← dotProduct_mulVec,
      ← dotProduct_mulVec]
    unfold dotProduct at ht
    rw [Fin.sum_univ_add (a := k) (b := l)] at ht
    simpa only [dotProduct,v,Fin.append_left,Fin.append_right,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      add_zero] using ht
  have hu := (isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp (designRoot_inj hz))
  rw [← he,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]

end CLRT.Raw
