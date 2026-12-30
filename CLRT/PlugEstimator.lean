module

public import CLRT.PlugRecalibrated
public import CLRT.TheoremOne
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Link the residual blocks to the displayed estimator in `sec:plugin`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Raw (row_statistic designEquiv designRoot designRoot_symm designRoot_sq columnMatrix blocks)
variable {n k N m : ℕ} {β₀ γ : ℝ}

def dataMatrix (Y : Columns N) : Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i => ![Y.1 i,Y.2 i]

def residualMatrix (Z : Matrix (Fin N) (Fin k) ℝ) :=
  1 - Z * (Zᵀ * Z)⁻¹ * Zᵀ

def estimate (Z : Matrix (Fin (k+m)) (Fin k) ℝ) (Y : Columns (k+m)) : Raw.Cov :=
  (m:ℝ)⁻¹ • ((dataMatrix Y)ᵀ * residualMatrix Z * dataMatrix Y)

theorem estimated_transform (Z : Matrix (Fin (k+m)) (Fin k) ℝ) (Y : Columns (k+m))
    (C : Coordinates) : estimate Z (Raw.B C _ Y) = (columnMatrix C)ᵀ * estimate Z Y * columnMatrix C := by
  have he : dataMatrix (Raw.B C _ Y) = dataMatrix Y * columnMatrix C := by
    ext i j
    exact congrFun (Raw.B_row C Y i) j
  simp only [estimate,he,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

section Instrument
variable (Z : Matrix (Fin (k+m)) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
include hz hH

theorem residual_inner (x y : Fin (k+m) → ℝ) :
    x ⬝ᵥ (residualMatrix Z *ᵥ y) =
      (Raw.splitColumn H x).2 ⬝ᵥ (Raw.splitColumn H y).2 := by
  let U := (designRoot Z)⁻¹ * Zᵀ
  have ht : Uᵀ * U = Z * (Zᵀ * Z)⁻¹ * Zᵀ := by
    unfold U
    rw [transpose_mul,transpose_transpose,transpose_nonsing_inv,designRoot_symm,
      ← designRoot_sq Z,Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  have hs (v : Fin (k+m) → ℝ) : (Raw.splitColumn H v).1 = U *ᵥ v := by
    rw [Raw.splitColumn_apply,Raw.split_apply,row_statistic hz hH,mulVec_mulVec]
  have he : x ⬝ᵥ y = (Raw.splitColumn H x).1 ⬝ᵥ (Raw.splitColumn H y).1 +
      (Raw.splitColumn H x).2 ⬝ᵥ (Raw.splitColumn H y).2 := by
    have hh := rotate_dot H x y
    unfold colDot at hh
    rw [Fin.sum_univ_add (a:=k) (b:=m)] at hh
    exact hh.symm
  rw [residualMatrix,sub_mulVec,one_mulVec,dotProduct_sub,he,hs x,hs y,← ht,
    ← mulVec_mulVec y Uᵀ U,dotProduct_mulVec x,vecMul_transpose,add_sub_cancel_left]

def symmetric (A : Plug.Mat) : Raw.Cov := !![A.1,A.2.1;A.2.1,A.2.2]

theorem estimate_eq (Y : Columns (k+m)) :
    estimate Z Y = (m:ℝ)⁻¹ • symmetric (Plug.scatter (blocks H Y).2) := by
  unfold estimate
  congr 1
  let x := (Raw.splitColumn H Y.1).2
  let y := (Raw.splitColumn H Y.2).2
  have he (i j : Fin 2) :
      ((dataMatrix Y)ᵀ * residualMatrix Z * dataMatrix Y) i j =
      (Raw.splitColumn H (fun r => dataMatrix Y r i)).2 ⬝ᵥ
        (Raw.splitColumn H (fun r => dataMatrix Y r j)).2 := by
    rw [← residual_inner Z hz H hH, Matrix.mul_assoc]
    rfl
  ext i j
  rw [he]
  have hx : (fun r => dataMatrix Y r 0) = Y.1 := rfl
  have hy : (fun r => dataMatrix Y r 1) = Y.2 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [hx,hy,Raw.blocks_apply,Plug.scatter,symmetric,colSq,colDot,dotProduct,sq,mul_comm]

theorem statistics_eq (Y : Columns (k+m)) (C : Coordinates) :
    Raw.statistics C Z Y = (Raw.observe C H Y).1 := by
  rw [Raw.observe_fst,row_statistic hz hH,row_statistic hz hH]
  rfl

end Instrument

open Plug (scatter pd)
open PlugSize (firstSD secondSD coef)

/-- The whitening frame computed from the residuals of the transformed
columns. Both diagonal entries are positive. -/
def plugFrame (β₀ : ℝ) (hm : 0 < m) (r : Columns m) (hr : scatter r ∈ pd) : Coordinates :=
  ⟨β₀,(firstSD r)⁻¹,(secondSD r)⁻¹,-(coef r) / secondSD r,
    (inv_pos.mpr (Plug.sd_positive hm r hr).1).ne',
    (inv_pos.mpr (Plug.sd_positive hm r hr).2).ne'⟩

theorem observe_action (C : Coordinates) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m)) (Y : Columns (k+m)) :
    Raw.observe C H Y = action C.r₁ C.r₃ C.r₂ (adapt C.β₀ H Y) := by
  rw [Raw.observe,MeasurableEquiv.trans_apply,upper_B,upper_blocks]
  rfl

theorem observe_plugin (β₀ : ℝ) (hm : 0 < m) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (Y : Columns (k+m)) (hr : scatter (adapt β₀ H Y).2 ∈ pd) :
    let C := plugFrame β₀ hm _ hr
    let p := Raw.observe C H Y
    p.1 = PlugSize.plugin (adapt β₀ H Y) ∧ scatter p.2 = (m:ℝ) • Plug.Id2 := by
  intro C p
  unfold p
  rw [observe_action]
  refine ⟨?_,Plug.residual_white hm _ hr⟩
  let r := (adapt β₀ H Y).2
  let q := (adapt β₀ H Y).1
  change upper (firstSD r)⁻¹ (-(coef r) / secondSD r) (secondSD r)⁻¹ q =
    PlugSize.plugin (q,r)
  rw [upper,PlugSize.plugin,smul_sub,sub_eq_add_neg,←mul_smul]
  rw [show -coef r / secondSD r = -((secondSD r)⁻¹ * coef r) by ring,neg_smul,add_comm]

end CLRT.PlugRaw
