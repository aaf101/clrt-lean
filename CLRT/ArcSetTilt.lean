module

public import CLRT.ArcTrueLine

/-! Sign averaging and disagreement probabilities in `sec:arcproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

private theorem pair_floor (τ : Test (Columns k)) (m n : Fin k → ℝ) :
    2 * (∫ p, τ.reject p * expPair 0 n p ∂columnsLaw 0 0) ≤
      (∫ p, τ.reject p * expPair m n p ∂columnsLaw 0 0) +
      (∫ p, τ.reject p * expPair (-m) n p ∂columnsLaw 0 0) := by
  rw [← integral_const_mul, ← integral_add
    (τ.mul_integrable (pair_integrable m n)) (τ.mul_integrable (pair_integrable (-m) n))]
  refine integral_mono ((τ.mul_integrable (pair_integrable 0 n)).const_mul _)
    ((τ.mul_integrable (pair_integrable m n)).add
      (τ.mul_integrable (pair_integrable (-m) n))) (fun p => ?_)
  change 2 * (τ.reject p * expPair 0 n p) ≤
    τ.reject p * expPair m n p + τ.reject p * expPair (-m) n p
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (τ.bounds _).1
  have he : colDot (-m) p.1 = -colDot m p.1 := by simp [colDot,Finset.sum_neg_distrib]
  have hz : colDot 0 p.1 = 0 := by simp [colDot]
  rw [expPair,expPair,expPair,he,hz,zero_add,Real.exp_add,Real.exp_add,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h := Real.one_le_cosh (colDot m p.1)
  rw [Real.cosh_eq] at h
  linarith

private theorem power_floor (τ : Test Data) (a b : ℝ) (hu : colSq u = 1) :
    Real.exp (-(a^2)/2) * meanPower τ 0 b u ≤ meanPower τ a b u := by
  have hp := pair_floor (asTest τ k) (a • u) (b • u)
  have he := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-((a^2+b^2)/2))).le
  have hneg := meanPower_neg τ a b u
  have ht (x : ℝ) :
      meanPower τ x b u = Real.exp (-((x^2+b^2)/2)) *
        ∫ p, (asTest τ k).reject p * expPair (x • u) (b • u) p ∂columnsLaw 0 0 := by
    rw [meanPower,pair_tilt,colSq_smul,colSq_smul,hu,mul_one,mul_one]
  rw [ht (-a),ht a,neg_sq,neg_smul] at hneg
  rw [ht 0,ht a, zero_pow (by decide : 2 ≠ 0), zero_add,zero_smul,← mul_assoc,
    ← Real.exp_add,show -(a^2)/2 + -(b^2/2) = -((a^2+b^2)/2) by ring]
  linarith

/-- `sec:arcproof`. Sign symmetry lets one transfer the null disagreement
bound to alternatives near the true line. -/
theorem disagreement_floor (φ ψ : Test Data) (a b : ℝ) (hu : colSq u = 1) :
    Real.exp (-(a^2)/2) *
      disagreement (columnsLaw 0 (b • u)) (asTest ψ k) (asTest φ k) ≤
      disagreement (columnsLaw (a • u) (b • u)) (asTest ψ k) (asTest φ k) := by
  have h := power_floor (diff ψ φ) a b hu
  rw [meanPower,zero_smul] at h
  exact h

end CLRT.Arc

