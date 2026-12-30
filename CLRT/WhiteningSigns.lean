module

public import CLRT.Whitening
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Matrix
namespace CLRT.Raw

variable {A B' Ω : Matrix (Fin 2) (Fin 2) ℝ}

private theorem triangular_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (ho : Qᵀ * Q = 1) (ht : Q 1 0 = 0) :
    ∃ s t : ℝ, s^2 = 1 ∧ t^2 = 1 ∧ Q = diagonal ![s,t] := by
  have he (i j : Fin 2) := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) ho
  have h₁ := he 0 0
  have h₂ := he 1 1
  have hz := he 0 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,ht] at h₁ h₂ hz
  have hn : Q 0 0 ≠ 0 := fun h => by rw [h,zero_mul] at h₁;exact zero_ne_one h₁
  have hu : Q 0 1 = 0 := hz.resolve_left hn
  rw [hu,zero_mul,zero_add] at h₂
  refine ⟨Q 0 0,Q 1 1,by rw [sq,h₁],by rw [sq,h₂],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal,ht,hu]

/-- Two whiteners that send the same null row to the second coordinate
differ only by column signs, as used in `sec:plugproof`. -/
theorem whitening_signs (β₀ : ℝ) (hA : Aᵀ * Ω * A = 1)
    (hB : B'ᵀ * Ω * B' = 1) (ha : (![β₀,(1:ℝ)] ᵥ* A) 0 = 0)
    (hb : (![β₀,(1:ℝ)] ᵥ* B') 0 = 0) :
    ∃ s t : ℝ, s^2 = 1 ∧ t^2 = 1 ∧ B' = A * diagonal ![s,t] := by
  have hu := isUnit_det_of_left_inverse hA
  let Q := A⁻¹ * B'
  have he : A * Q = B' := mul_nonsing_inv_cancel_left _ _ hu
  have ho : Qᵀ * Q = 1 := by
    rw [← he,transpose_mul,← Matrix.mul_assoc _ A Q,Matrix.mul_assoc Qᵀ Aᵀ Ω,
      Matrix.mul_assoc Qᵀ _ A,hA,Matrix.mul_one] at hB
    exact hB
  have ht : Q 1 0 = 0 := by
    obtain ⟨C,hc,hC⟩ := aligned_coordinates β₀ hu ha
    rw [← he,← vecMul_vecMul,← hC,columnMatrix_signal,hc] at hb
    simp [vecMul,dotProduct,Fin.sum_univ_two,C.hr₂] at hb
    exact hb
  obtain ⟨s,t,hs,ht,hq⟩ := triangular_orthogonal ho ht
  exact ⟨s,t,hs,ht,by rw [← hq,he]⟩


/-- The actual transformed columns in `eq:experiment` agree up to signs
for every observation, even before projecting onto instrument space. -/
theorem B_signs (C D : Coordinates) (h : C.β₀ = D.β₀)
    (hC : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (hD : (columnMatrix D)ᵀ * Ω * columnMatrix D = 1) :
    ∃ s t : ℝ, s^2 = 1 ∧ t^2 = 1 ∧ ∀ (N : ℕ) (Y : Columns N),
      B D N Y = (s • (B C N Y).1,t • (B C N Y).2) := by
  obtain ⟨s,t,hs,ht,he⟩ := whitening_signs C.β₀ hC hD
    (by simp [columnMatrix_signal]) (by simp [columnMatrix_signal,h])
  refine ⟨s,t,hs,ht,?_⟩
  intro N Y
  have hi (i : Fin N) := B_row D Y i
  simp_rw [he,← vecMul_vecMul,← B_row] at hi
  apply Prod.ext
  · funext i
    simpa [vecMul,dotProduct,Fin.sum_univ_two,diagonal,mul_comm] using congrFun (hi i) 0
  · funext i
    simpa [vecMul,dotProduct,Fin.sum_univ_two,diagonal,mul_comm] using congrFun (hi i) 1

/-- In particular the test based on reduced statistics does not depend
on the sign convention for a valid whitening in `eq:experiment`. -/
theorem B_reject_eq (C D : Coordinates) (h : C.β₀ = D.β₀)
    (hC : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (hD : (columnMatrix D)ᵀ * Ω * columnMatrix D = 1)
    {N : ℕ} (φ : Test Data) (Y : Columns N) :
    (asTest φ N).reject (B D N Y) = (asTest φ N).reject (B C N Y) := by
  obtain ⟨s,t,hs,ht,he⟩ := B_signs C D h hC hD
  rw [he N Y]
  have hs' := sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2 = 1^2 by simpa using hs)
  have ht' := sq_eq_sq_iff_eq_or_eq_neg.mp (show t^2 = 1^2 by simpa using ht)
  rcases hs' with rfl|rfl <;> rcases ht' with rfl|rfl <;>
    simp [(separate_signs φ _ _).1,(separate_signs φ _ _).2]


open MeasureTheory Conditional

private theorem sign_gaussian (N : ℕ) {s : ℝ} (hs : s^2 = 1) :
    MeasurePreserving (fun x : Fin N → ℝ => s • x) (gaussian 0) (gaussian 0) := by
  refine ⟨by fun_prop,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2 = 1^2 by simpa using hs) with rfl|rfl
  · simp
  · simp only [neg_smul,one_smul]
    exact rotate_gaussian (LinearIsometryEquiv.neg ℝ (E := Vec N))

/-- The original sampling law in `eq:experiment` is independent of the
chosen whitener for a given covariance and null coefficient. -/
theorem rawLaw_whitening_eq (C D : Coordinates) (h : C.β₀ = D.β₀)
    (hC : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (hD : (columnMatrix D)ᵀ * Ω * columnMatrix D = 1)
    {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) (p : ℝ × (Fin k → ℝ)) :
    rawLaw C Z p = rawLaw D Z p := by
  obtain ⟨s,t,hs,ht,he⟩ := B_signs C D h hC hD
  let S (Y : Columns N) := (s • Y.1,t • Y.2)
  have hS : MeasurePreserving S (columnsLaw 0 0) (columnsLaw 0 0) :=
    (sign_gaussian N hs).prod (sign_gaussian N ht)
  have hf (Y : Columns N) : (B D N).symm (S Y) = (B C N).symm Y := by
    apply (B D N).injective
    rw [MeasurableEquiv.apply_symm_apply,he,MeasurableEquiv.apply_symm_apply]
  unfold rawLaw
  conv_rhs => rw [← hS.map_eq]
  rw [Measure.map_map (by exact measurable_const.add (B D N).symm.measurable) hS.measurable]
  simp only [Function.comp_def,hf]

end CLRT.Raw

