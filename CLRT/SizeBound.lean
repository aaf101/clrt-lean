module

public import CLRT.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dependence of the uniform gain constant on the level -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT
variable {k : ℕ}

/-- Section `sec:main`, following `eq:gain`. Likelihood ratio of the
alternative (1,0,u) relative to the central pair for a unit direction u. -/
def unitLR (u : Fin k → ℝ) (p : Columns k) : ℝ :=
  Real.exp (-(1/2)) * expPair u 0 p

/-- Section `sec:main`. The likelihood-ratio identity for a unit shift. -/
theorem unit_tilt {u : Fin k → ℝ} (hu : colSq u = 1) (τ : Test (Columns k)) :
    (∫ p, τ.reject p ∂columnsLaw u 0) =
      ∫ p, τ.reject p * unitLR u p ∂columnsLaw 0 0 := by
  rw [pair_tilt u 0 τ, hu, (colSq_eq_zero (0 : Fin k → ℝ)).mpr rfl, add_zero,
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by dsimp [unitLR]; ring

private theorem unitLR_sq (u : Fin k → ℝ) (p : Columns k) :
    unitLR u p ^ 2 = Real.exp 1 * (Real.exp (-2) * expPair ((2:ℝ) • u) 0 p) := by
  have hd : colDot ((2:ℝ) • u) p.1 = 2 * colDot u p.1 := by
    simp [colDot, Finset.mul_sum, mul_assoc]
  have hz : colDot (0 : Fin k → ℝ) p.2 = 0 := by simp [colDot]
  unfold unitLR expPair
  rw [hd, hz, add_zero, add_zero, sq, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Section `sec:main`. The exact second moment of the unit-shift likelihood. -/
theorem unitLR_second_moment {u : Fin k → ℝ} (hu : colSq u = 1) :
    Integrable (fun p => unitLR u p ^ 2) (columnsLaw 0 0) ∧
    (∫ p, unitLR u p ^ 2 ∂columnsLaw 0 0) = Real.exp 1 := by
  let τ : Test (Columns k) := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  have h := pair_tilt ((2:ℝ) • u) 0 τ
  have hx : -((colSq ((2:ℝ) • u) + colSq (0 : Fin k → ℝ)) / 2) = -2 := by
    rw [colSq_smul, hu, (colSq_eq_zero (0 : Fin k → ℝ)).mpr rfl]
    norm_num
  rw [hx] at h
  simp [τ] at h
  simp_rw [unitLR_sq]
  constructor
  · exact ((pair_integrable _ _).const_mul _).const_mul _
  · rw [integral_const_mul, integral_const_mul, ← h, mul_one]

private theorem unit_power_sq {u : Fin k → ℝ} (hu : colSq u = 1)
    (τ : Test (Columns k)) :
    (∫ p, τ.reject p ∂columnsLaw u 0)^2 ≤ Real.exp 1 * ∫ p, τ.reject p ∂columnsLaw 0 0 := by
  rw [unit_tilt hu]
  let P := columnsLaw (k := k) 0 0
  let I := ∫ p, τ.reject p * unitLR u p ∂P
  let e := Real.exp 1
  have he : 0 < e := Real.exp_pos _
  have hi : Integrable (fun p => τ.reject p * unitLR u p) P :=
    τ.mul_integrable ((pair_integrable u 0).const_mul _)
  obtain ⟨hi₂, h₂⟩ := unitLR_second_moment hu
  have hl : Integrable (fun p => (2*e*I)*(τ.reject p * unitLR u p)) P :=
    hi.const_mul _
  have hr : Integrable (fun p => I^2 * unitLR u p ^ 2 + e^2 * τ.reject p) P :=
    (hi₂.const_mul _).add ((τ.integrable P).const_mul _)
  have h := integral_mono hl hr (by
    intro p
    have hp := τ.bounds p
    have hsq : τ.reject p^2 ≤ τ.reject p := by
      linarith only [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
    linarith only [sq_nonneg (I * unitLR u p - e * τ.reject p),
      mul_le_mul_of_nonneg_left hsq (sq_nonneg e)])
  rw [integral_add (hi₂.const_mul _) ((τ.integrable P).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, h₂] at h
  change 2*e*I*I ≤ I^2*e + e^2*(∫ p, τ.reject p ∂P) at h
  change I^2 ≤ e * (∫ p, τ.reject p ∂P)
  apply le_of_mul_le_mul_left _ he
  linarith only [h]

private def complementTest {Ω : Type*} [MeasurableSpace Ω] (τ : Test Ω) : Test Ω where
  reject x := 1 - τ.reject x
  measurable := measurable_const.sub τ.measurable
  bounds x := ⟨sub_nonneg.mpr (τ.bounds x).2, sub_le_self _ (τ.bounds x).1⟩

private theorem complement_integral {Ω : Type*} [MeasurableSpace Ω] (τ : Test Ω)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (∫ p, (complementTest τ).reject p ∂P) = 1 - ∫ p, τ.reject p ∂P := by
  simp [complementTest, integral_sub (integrable_const _) (τ.integrable P)]

/-- Section `sec:main`, following the proof of `thm:main` for k=1.
Cauchy–Schwarz applied to both rejections and acceptances gives the
stated dependence on the common central size. -/
theorem Improvement.level_bound {α ξ δ : ℝ} {φ ψ : Test Data}
    (imp : Improvement k α ξ φ ψ δ) (hφ : CondSimilar α (asTest φ k))
    {u : Fin k → ℝ} (hu : colSq u = 1) :
    δ * Real.exp (-(1/2)) ≤ Real.sqrt (Real.exp 1 * min α (1-α)) := by
  let χ := asTest ψ k
  let τ := asTest φ k
  have hg : δ * Real.exp (-(1/2)) ≤
      (∫ p, χ.reject p ∂columnsLaw u 0) - ∫ p, τ.reject p ∂columnsLaw u 0 := by
    simpa [χ, τ, gainFloor, meanPower, neg_div] using imp.gain 1 0 u hu one_ne_zero
  have h₁ : (∫ p, χ.reject p ∂columnsLaw u 0)^2 ≤ Real.exp 1 * α := by
    have h := unit_power_sq hu χ
    rw [show (∫ p, χ.reject p ∂columnsLaw 0 0) = α from condSimilar_null imp.size 0] at h
    exact h
  have h₂ : (1 - ∫ p, τ.reject p ∂columnsLaw u 0)^2 ≤ Real.exp 1 * (1-α) := by
    have h := unit_power_sq hu (complementTest τ)
    rw [complement_integral, complement_integral,
      show (∫ p, τ.reject p ∂columnsLaw 0 0) = α from condSimilar_null hφ 0] at h
    exact h
  rcases le_total α (1-α) with h | h
  · rw [min_eq_left h]
    have hp : 0 ≤ ∫ p, τ.reject p ∂columnsLaw u 0 := integral_nonneg fun p => (τ.bounds p).1
    exact hg.trans ((sub_le_self _ hp).trans (Real.le_sqrt_of_sq_le h₁))
  · rw [min_eq_right h]
    have hp : (∫ p, χ.reject p ∂columnsLaw u 0) ≤ 1 := by
      simpa using integral_mono (χ.integrable (columnsLaw u 0))
        (integrable_const (1:ℝ)) (fun x => (χ.bounds x).2)
    exact hg.trans ((sub_le_sub_right hp _).trans (Real.le_sqrt_of_sq_le h₂))

/-- Section `sec:main`, endpoint limitation of `eq:gain`. For any positive
candidate lower bound there is a neighborhood of both endpoints on which
every possible gain constant is smaller, uniformly over the agreement
cutoff and the improving test. -/
theorem no_uniform_gain_at_endpoints (k : ℕ) (hk : 0 < k)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ α ∈ Ioo (0:ℝ) 1, (α < η ∨ 1-α < η) →
      ∀ (ξ δ : ℝ) (φ ψ : Test Data), CondSimilar α (asTest φ k) →
        Improvement k α ξ φ ψ δ → δ < δ₀ := by
  let u : Fin k → ℝ := Pi.single (⟨0,hk⟩ : Fin k) 1
  have hu : colSq u = 1 := by simp [colSq, u, Pi.single_apply, ite_pow]
  let η := (δ₀ * Real.exp (-(1/2))) ^ 2 / Real.exp 1
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, ?_⟩
  intro α _ hα ξ δ φ ψ hφ imp
  have hm : min α (1-α) < η := by
    rcases hα with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt h
  have hl := (lt_div_iff₀ (Real.exp_pos 1)).mp hm
  rw [mul_comm] at hl
  have hs := (Real.sqrt_lt' (mul_pos hδ₀ (Real.exp_pos (-(1/2))))).mpr hl
  exact (mul_lt_mul_iff_of_pos_right (Real.exp_pos _)).mp ((imp.level_bound hφ hu).trans_lt hs)

end CLRT
