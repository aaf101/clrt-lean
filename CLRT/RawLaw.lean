module

public import CLRT.Reduction
import Mathlib.Tactic.FunProp

/-!
# Original observations and whitening of the reduced-form errors

The structural columns have means β Zπ and Zπ. The Gaussian error is
specified by applying the inverse of a nonsingular rowwise whitening map
to two independent standard Gaussian columns.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace CLRT.Raw

open Conditional (gaussian)

variable {N k : ℕ}

/-- `eq:experiment`. Right multiplication by the whitening matrix B in
the coordinates of Section 2.1. Its inverse unwhitens the two columns. -/
def B (C : Coordinates) (N : ℕ) : Columns N ≃ᵐ Columns N where
  toFun Y := (C.r₁ • (Y.1 - C.β₀ • Y.2), C.r₂ • Y.2 + C.r₃ • (Y.1 - C.β₀ • Y.2))
  invFun U :=
    let R := C.r₁⁻¹ • U.1
    let X := C.r₂⁻¹ • (U.2 - C.r₃ • R)
    (R + C.β₀ • X, X)
  left_inv Y := by
    simp only [inv_smul_smul₀ C.hr₁,add_sub_cancel_right,inv_smul_smul₀ C.hr₂,
      sub_add_cancel,Prod.mk.eta]
  right_inv U := by
    simp only [add_sub_cancel_right,smul_inv_smul₀ C.hr₁,smul_inv_smul₀ C.hr₂,
      sub_add_cancel,Prod.mk.eta]
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- `eq:experiment`. The full sampling law of Y = Zπ(β,1) + V. -/
def rawLaw (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ)
    (p : ℝ × (Fin k → ℝ)) : Measure (Columns N) :=
  (columnsLaw 0 0).map fun U =>
    (p.1 • Z.mulVec p.2,Z.mulVec p.2) + (B C N).symm U

instance (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ) (p : ℝ × (Fin k → ℝ)) :
    IsProbabilityMeasure (rawLaw C Z p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const.add (B C N).symm.measurable).aemeasurable).mpr inferInstance


theorem B_add (C : Coordinates) (Y U : Columns N) :
    B C N (Y+U) = B C N Y + B C N U := by
  have h : Y.1 + U.1 - C.β₀ • (Y.2+U.2) =
      (Y.1 - C.β₀ • Y.2) + (U.1 - C.β₀ • U.2) := by
    rw [smul_add, sub_add_sub_comm]
  change (C.r₁ • (Y.1 + U.1 - C.β₀ • (Y.2+U.2)),
    C.r₂ • (Y.2+U.2) + C.r₃ • (Y.1 + U.1 - C.β₀ • (Y.2+U.2))) = _
  rw [h,smul_add,smul_add,smul_add,add_add_add_comm]
  rfl

theorem B_mean (C : Coordinates) (β : ℝ) (x : Fin N → ℝ) :
    B C N (β • x,x) =
      ((C.r₁ * (β-C.β₀)) • x, (C.r₂ + C.r₃ * (β-C.β₀)) • x) := by
  rw [add_smul,mul_smul,mul_smul,sub_smul]
  rfl

/-- `eq:experiment`. Whitening leaves two independent Gaussian columns
and transforms the signal by the coefficients r₁, r₂ and r₃. -/
theorem rawLaw_map_B (C : Coordinates) (Z : Matrix (Fin N) (Fin k) ℝ)
    (p : ℝ × (Fin k → ℝ)) :
    (rawLaw C Z p).map (B C N) =
      columnsLaw ((C.r₁ * (p.1-C.β₀)) • Z.mulVec p.2)
        ((C.r₂ + C.r₃ * (p.1-C.β₀)) • Z.mulVec p.2) := by
  rw [rawLaw, Measure.map_map (B C N).measurable (by exact measurable_const.add (B C N).symm.measurable)]
  have h (m : Fin N → ℝ) : MeasurePreserving (fun x => m+x) (gaussian 0) (gaussian m) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian m⟩
  simp only [Function.comp_def,B_add,MeasurableEquiv.apply_symm_apply,B_mean]
  exact ((h _).prod (h _)).map_eq

end CLRT.Raw
