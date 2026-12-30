module

public import CLRT.PlugSizeRawPower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact scaling of the first-stage length in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Real

open Raw (columnMatrix designEquiv)
open Matrix

variable {k n m N : ℕ} {b c t x y α β₀ γ : ℝ}


/-- Norm of the null coefficient row in population-whitened coordinates. -/
def rowLength (β₀ : ℝ) (Ω : Cov) := strength (![β₀,(1:ℝ)] ᵥ* (CFC.sqrt Ω.val)⁻¹)

/-- First-stage strength in the design coordinates of the paper. -/
def stage (Z : Matrix (Fin N) (Fin k) ℝ) (v : Fin k → ℝ) :=
  √(v ⬝ᵥ ((Zᵀ * Z) *ᵥ v))

theorem stage_eq (Z : Matrix (Fin N) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    (v : Fin k → ℝ) :
    stage Z v = strength (designEquiv Z hz v) := by
  have he : (Raw.designRoot Z *ᵥ v) ⬝ᵥ (Raw.designRoot Z *ᵥ v) = v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) := by
    rw [← Raw.designRoot_sq,← mulVec_mulVec,dotProduct_mulVec v]
    conv => rhs; lhs; rw [←Raw.designRoot_symm Z,vecMul_transpose]
  rw [stage,←he]
  change √(_ ⬝ᵥ _) = strength (Raw.designRoot Z *ᵥ v)
  simp only [strength,colSq,sq,dotProduct]

private theorem row_sq {Ω : Cov} {C : Coordinates} (hc : C.β₀ = β₀)
    (hC : (columnMatrix C)ᵀ * Ω.1 * columnMatrix C = 1) :
    C.r₂ ^ 2 = (![β₀,(1:ℝ)] ᵥ* Ω.1⁻¹ ⬝ᵥ ![β₀,(1:ℝ)]) := by
  simpa [Coordinates.a, Coordinates.b, hc] using Raw.whitening_signal C hC β₀ 1

theorem rowLength_eq (Ω : Cov) {C : Coordinates} (hc : C.β₀ = β₀)
    (hC : (columnMatrix C)ᵀ * Ω.1 * columnMatrix C = 1) :
    rowLength β₀ Ω = |C.r₂| := by
  obtain ⟨D,hd,hD,O,ho,_,he⟩ := Raw.whitening_factor Ω.val Ω.property β₀
  let w := ![β₀,(1:ℝ)] ᵥ* (CFC.sqrt Ω.val)⁻¹
  have hj : w ⬝ᵥ w = (w ᵥ* O) ⬝ᵥ (w ᵥ* O) := by
    rw [←mulVec_transpose O w, dotProduct_mulVec,vecMul_mulVec,transpose_transpose,
      mul_eq_one_comm.mp ho,vecMul_one]
  have hh : (w ᵥ* O) = ![0,D.r₂] := he
  rw [hh] at hj
  have hs : colSq w = D.r₂^2 := by
    simpa [dotProduct,colSq,Fin.sum_univ_two,sq] using hj
  change √(colSq w) = _
  rw [hs,row_sq (Ω:=Ω) hd hD,←row_sq (Ω:=Ω) hc hC,sqrt_sq_eq_abs]

theorem rowLength_pos (β₀ : ℝ) (Ω : Cov) : 0 < rowLength β₀ Ω := by
  obtain ⟨C,hc,_,h₂,hC⟩ := positive_whitening Ω.val Ω.property β₀
  rw [rowLength_eq Ω hc hC]
  exact abs_pos.mpr h₂.ne'

theorem signal_length (Z : Matrix (Fin N) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    (v : Fin k → ℝ) (Ω : Cov) {C : Coordinates} (hc : C.β₀ = β₀)
    (hC : (columnMatrix C)ᵀ * Ω.1 * columnMatrix C = 1) :
    |C.b β₀ (strength (designEquiv Z hz v))| = stage Z v * rowLength β₀ Ω := by
  rw [Coordinates.b,hc,sub_self,mul_zero,add_zero,abs_mul,
    abs_of_nonneg (show 0 ≤ strength _ from sqrt_nonneg _),
    stage_eq Z hz v,rowLength_eq Ω hc hC]

end CLRT.PlugRaw
