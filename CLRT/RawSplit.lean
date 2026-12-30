module

public import CLRT.RawLaw

/-!
# Splitting the Gaussian rows

Both columns undergo the same orthogonal rotation. The first k rows
then carry the signal and the last l retain independent Gaussian noise.
The final coordinate permutation groups the two informative columns
together, leaving the two residual columns as the second observation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace CLRT.Raw

open Conditional (gaussian)

variable {k l N : ℕ}

def regroup {A D : Type*} [MeasurableSpace A] [MeasurableSpace D] :
    (A × D) × (A × D) ≃ᵐ (A × A) × (D × D) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem regroup_preserves {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (μ ν : Measure A) (ρ σ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving regroup ((μ.prod ρ).prod (ν.prod σ)) ((μ.prod ν).prod (ρ.prod σ)) := by
  have hs : MeasurePreserving Prod.swap (ρ.prod ν) (ν.prod ρ) := Measure.measurePreserving_swap
  have hm := (measurePreserving_prodAssoc ν ρ σ).comp
    ((hs.prod (MeasurePreserving.id σ)).comp
      ((measurePreserving_prodAssoc ρ ν σ).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ ν (ρ.prod σ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hm).comp (measurePreserving_prodAssoc μ ρ (ν.prod σ)))

/-- Split one column at row k, permitting an empty residual block. -/
def split (k l : ℕ) : (Fin (k+l) → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin l → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (k+l) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ))

theorem split_apply (v : Fin (k+l) → ℝ) :
    split k l v = (fun j => v (Fin.castAdd l j),fun j => v (Fin.natAdd k j)) := by
  rfl


theorem split_append (s : Fin k → ℝ) (r : Fin l → ℝ) :
    split k l (Fin.append s r) = (s,r) := by
  simp [split_apply,Fin.append_left,Fin.append_right]

theorem split_gaussian (v : Fin (k+l) → ℝ) :
    MeasurePreserving (split k l) (gaussian v)
      ((gaussian (split k l v).1).prod (gaussian (split k l v).2)) := by
  let μ := fun j => gaussianReal (v j) 1
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  have h := (measurePreserving_piCongrLeft (α := fun _ => ℝ) μ e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ => ℝ) (fun j => μ (e j))).comp h

def orthogonal (H : Vec N ≃ₗᵢ[ℝ] Vec N) : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) where
  toFun := rotate H
  invFun := rotate H.symm
  left_inv := by intro x; simp [rotate]
  right_inv := by intro x; simp [rotate]
  measurable_toFun := rotate_measurable H
  measurable_invFun := rotate_measurable H.symm

/-- `eq:experiment`. Rotate a single column and split the rows. -/
def splitColumn (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) :
    (Fin (k+l) → ℝ) ≃ᵐ (Fin k → ℝ) × (Fin l → ℝ) :=
  (orthogonal H).trans (split k l)

theorem splitColumn_apply (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) (v : Fin (k+l) → ℝ) :
    splitColumn H v = split k l (rotate H v) := rfl

theorem splitColumn_gaussian (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) (v : Fin (k+l) → ℝ) :
    MeasurePreserving (splitColumn H) (gaussian v)
      ((gaussian (splitColumn H v).1).prod (gaussian (splitColumn H v).2)) :=
  (split_gaussian (rotate H v)).comp
    (show MeasurePreserving (rotate H) (gaussian v) (gaussian (rotate H v)) from
      ⟨rotate_measurable H,rotate_shift H v⟩)


/-- `eq:experiment`. The same orthogonal map acts on both columns. -/
def blocks (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) : Columns (k+l) ≃ᵐ Columns k × Columns l :=
  ((splitColumn H).prodCongr (splitColumn H)).trans regroup

theorem blocks_apply (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) (p : Columns (k+l)) :
    blocks H p =
      (((splitColumn H p.1).1,(splitColumn H p.2).1),((splitColumn H p.1).2,(splitColumn H p.2).2)) := rfl

/-- Orthogonally transformed columns split into independent Gaussian blocks. -/
theorem columnsLaw_blocks (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) (s t : Fin (k+l) → ℝ) :
    (columnsLaw s t).map (blocks H) =
      (columnsLaw (splitColumn H s).1 (splitColumn H t).1).prod (columnsLaw (splitColumn H s).2 (splitColumn H t).2) := by
  have h := (splitColumn_gaussian H s).prod (splitColumn_gaussian H t)
  exact ((regroup_preserves _ _ _ _).comp h).map_eq

/-- The raw-data equivalence. Its first component yields S and T, and
its second component contains the orthogonal residuals. -/
def observe (C : Coordinates) (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) :
    Columns (k+l) ≃ᵐ Columns k × Columns l :=
  (B C (k+l)).trans (blocks H)

theorem observe_fst (C : Coordinates) (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
    (p : Columns (k+l)) :
    (observe C H p).1 =
      ((fun j => rotate H (B C (k+l) p).1 (Fin.castAdd l j)),
       (fun j => rotate H (B C (k+l) p).2 (Fin.castAdd l j))) := rfl


variable (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
  (θ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
  (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
  (hH : ∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0)

include hH

private theorem splitColumn_mean (π : Fin k → ℝ) (a : ℝ) :
    splitColumn H (a • Z.mulVec π) = (a • θ π,0) := by
  have hs : rotate H (a • Z.mulVec π) = a • rotate H (Z.mulVec π) := by
    unfold rotate
    rw [show (WithLp.toLp 2 (a • Z.mulVec π) : Vec (k+l)) =
      a • WithLp.toLp 2 (Z.mulVec π) from rfl,map_smul]
    rfl
  rw [splitColumn_apply,hs,hH,split_apply]
  simp [Fin.append_left,Fin.append_right]
  exact ⟨rfl,rfl⟩

/-- `eq:experiment`. Independence of the residual pair and the two
structural columns, for every structural parameter including π = 0. -/
theorem rawLaw_observe (p : ℝ × (Fin k → ℝ)) :
    (rawLaw C Z p).map (observe C H) =
      (structuralLaw C k (p.1,θ p.2)).prod (columnsLaw (k := l) 0 0) := by
  rw [observe,MeasurableEquiv.coe_trans,
    ← Measure.map_map (blocks H).measurable (B C (k+l)).measurable,
    rawLaw_map_B,columnsLaw_blocks,splitColumn_mean Z θ H hH,splitColumn_mean Z θ H hH]
  rfl

end CLRT.Raw
