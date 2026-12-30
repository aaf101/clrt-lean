module

public import CLRT.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory
namespace CLRT.Inversion

variable {k : ℕ}

private def accept (φ : Test Data) (k : ℕ) : Test (Columns k) where
  reject x := 1 - (asTest φ k).reject x
  measurable := measurable_const.sub (asTest φ k).measurable
  bounds x := ⟨sub_nonneg.mpr ((asTest φ k).bounds x).2,
    sub_le_self _ ((asTest φ k).bounds x).1⟩

private theorem accept_integral (φ : Test Data) (m n : Fin k → ℝ) :
    (∫ p, (accept φ k).reject p ∂columnsLaw m n) =
    1 - ∫ p, (asTest φ k).reject p ∂columnsLaw m n := by
  simp only [accept]
  rw [integral_sub (integrable_const _) ((asTest φ k).integrable _)]
  simp

private theorem paired_lower (τ : Test (Columns k)) (m n : Fin k → ℝ) :
    2 * (∫ p, τ.reject p ∂columnsLaw 0 0) ≤
    (∫ p, τ.reject p * expPair m n p ∂columnsLaw 0 0) +
      ∫ p, τ.reject p * expPair (-m) (-n) p ∂columnsLaw 0 0 := by
  rw [← integral_const_mul,← integral_add (τ.mul_integrable (pair_integrable m n))
    (τ.mul_integrable (pair_integrable (-m) (-n)))]
  apply integral_mono ((τ.integrable _).const_mul _) ((τ.mul_integrable
    (pair_integrable m n)).add (τ.mul_integrable (pair_integrable (-m) (-n))))
  intro p
  have h := Real.one_le_cosh (colDot m p.1 + colDot n p.2)
  rw [Real.cosh_eq,neg_add] at h
  change 2*τ.reject p ≤ τ.reject p * expPair m n p + τ.reject p * expPair (-m) (-n) p
  rw [← mul_add,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (τ.bounds _).1
  simp only [expPair,colDot,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  unfold colDot at h
  linarith only [h]


/-- For these sign-invariant tests the two opposite tilts have equal
acceptance probabilities. Their average likelihood ratio is bounded below
by exp(−R²/2), yielding a strengthened form of `cor:inversion`. -/
theorem symmetric_floor {α : ℝ} {φ : Test Data} (hs : CondSimilar α (asTest φ k))
    (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    (1-α) * Real.exp (-((a^2+b^2)/2)) ≤ 1 - meanPower φ a b u := by
  have h := mul_le_mul_of_nonneg_left (paired_lower (accept φ k) (a • u) (b • u))
    (Real.exp_pos (-((a^2+b^2)/2))).le
  have tilt (x y : ℝ) :
      1 - meanPower φ x y u =
      Real.exp (-((x^2+y^2)/2)) * ∫ p, (accept φ k).reject p *
        expPair (x • u) (y • u) p ∂columnsLaw 0 0 := by
    rw [meanPower,← accept_integral, pair_tilt, colSq_smul,colSq_smul,hu,mul_one,mul_one]
  have hp : meanPower φ (-a) (-b) u = meanPower φ a b u := by
    rw [← meanPower_abs φ (-a) (-b) hu,abs_neg,abs_neg,meanPower_abs _ _ _ hu]
  have h' := tilt (-a) (-b)
  rw [hp,neg_sq,neg_sq,neg_smul,neg_smul] at h'
  rw [accept_integral,condSimilar_null hs,mul_add,← tilt,← h'] at h
  linarith only [h]

/-- The inclusion bound in `cor:inversion` for the actual Gaussian
mean experiment. No restriction on the two signed means is needed. -/
theorem acceptance_floor {α : ℝ} {φ : Test Data} (hs : CondSimilar α (asTest φ k))
    (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) :
    (1-α)^2 * Real.exp (-(a^2+b^2)) ≤ 1 - meanPower φ a b u := by
  have h : α ∈ Set.Icc (0:ℝ) 1 := by
    rw [← condSimilar_null hs 0]
    refine ⟨integral_nonneg fun p => ((asTest φ k).bounds p).1,?_⟩
    simpa using integral_mono ((asTest φ k).integrable (columnsLaw 0 0))
      (integrable_const (1:ℝ)) (fun p => ((asTest φ k).bounds p).2)
  apply le_trans _ (symmetric_floor hs a b u hu)
  apply mul_le_mul _ _ (Real.exp_pos _).le (sub_nonneg.mpr h.2)
  · nlinarith [h.1,h.2]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a,sq_nonneg b])

end CLRT.Inversion

