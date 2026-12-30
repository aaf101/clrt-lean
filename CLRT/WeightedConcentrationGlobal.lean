module

public import CLRT.WeightedConcentrationKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale

private theorem log_poly {A R : ℝ} (hA : 1 ≤ A) (hR : 0 ≤ R) :
    Real.log (1+A+R) ≤ Real.log (1+A) + R/A := by
  have h := zero_lt_one.trans_le hA
  have he := Real.log_le_sub_one_of_pos (show 0 < (1+A+R)/(1+A) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at he
  have hr : (1+A+R)/(1+A) - 1 = R/(1+A) := by field_simp; ring
  rw [hr] at he
  linarith only [he, div_le_div_of_nonneg_left hR h (by linarith : A ≤ 1+A)]

private theorem tilted_square {A R d ε τ : ℝ} (hτ : 0 < τ) (hA : 1 ≤ A)
    (hd : 0 ≤ d) (hε : ε ≤ 1) :
    (1+ε)*A*R + d*R/A ≤ τ*R^2/2 + (1+ε)^2*A^2/(2*τ) + (2*d/τ + d^2/(2*τ)) := by
  have h := zero_lt_one.trans_le hA
  have he : (1+ε)*A*R + d*R/A =
      τ*R^2/2 + (1+ε)^2*A^2/(2*τ) + d*(1+ε)/τ + d^2/(2*τ*A^2) -
        (τ*R - (1+ε)*A - d/A)^2 / (2*τ) := by
    field_simp
    ring
  have hc : d*(1+ε)/τ ≤ 2*d/τ :=
    div_le_div_of_nonneg_right (by nlinarith) hτ.le
  have hp := div_le_div_of_nonneg_left (sq_nonneg d)
    (show 0 < 2*τ by positivity) (show 2*τ ≤ 2*τ*A^2 by
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA))
  linarith only [he,hc,hp,div_nonneg (sq_nonneg (τ*R - (1+ε)*A - d/A))
    (show 0 ≤ 2*τ by positivity)]

/-- Uniform constant in the polynomial prefactor following `eq:scale`. -/
def envelopeConstant (τ m C : ℝ) := Real.exp (2*(m+C)/τ + (m+C)^2/(2*τ))

private theorem weighted_term {A τ m ε C : ℝ} (hτ : 0 < τ) (hA : 1 ≤ A)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hε : ε ≤ 1) (x : Alt) :
    envelope m C ε A (radius x) ≤
      (1+A)^m * envelopeConstant τ m C * Real.exp (((1+ε)^2-1)*A^2/(2*τ)) *
        (tilt τ x * Real.exp (A^2/(2*τ))) := by
  have hAp := zero_lt_one.trans_le hA
  have hr := radius_pos x
  have hs : radius x ^ 2 = x.a ^ 2 + x.b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [envelope, envelopeConstant, tilt, ← hs, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by positivity)]
  simp only [← Real.exp_add, Real.exp_le_exp]
  have he : ((1+ε)^2-1)*A^2/(2*τ) = (1+ε)^2*A^2/(2*τ) - A^2/(2*τ) := by ring
  rw [he]
  have h₀ := mul_le_mul_of_nonneg_right (log_poly hA hr.le) hm
  have h₁ := tilted_square (R := radius x) hτ hA (add_nonneg hm hC) hε
  simp only [div_eq_mul_inv] at h₀ h₁ ⊢
  linarith only [h₀,h₁]

/-- Uniform (unrestricted) polynomial-exponential bound following `eq:scale`. -/
theorem envelope_total {k : ℕ} (i : Fin k) {A τ m ε C : ℝ} (hτ : 0 < τ) (hA : 1 ≤ A)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hε : ε ≤ 1) (μ : FinitePrior Alt)
    (hN : Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ)
    (S : Finset μ.indices) :
    (∑ x ∈ S, μ.weight x * envelope m C ε A (radius x)) / N i A μ ≤
      (1+A)^m * envelopeConstant τ m C * Real.exp (((1+ε)^2-1)*A^2/(2*τ)) * A^(k+4) := by
  have hAp := zero_lt_one.trans_le hA
  let D := (1+A)^m * envelopeConstant τ m C * Real.exp (((1+ε)^2-1)*A^2/(2*τ))
  have hD : 0 ≤ D := by unfold D envelopeConstant; positivity
  have h₁ := (div_le_iff₀ (pow_pos hAp (k+4))).mp hN
  rw [div_le_iff₀ (N_pos i hAp μ)]
  change _ ≤ D * A^(k+4) * N i A μ
  rw [mul_assoc, mul_comm (A^(k+4))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hD)
  rw [Z, tiltNormalizer, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) ?_)
  · intro x _
    refine (mul_le_mul_of_nonneg_left (weighted_term hτ hA hm hC hε x) (μ.nonneg x)).trans_eq ?_
    unfold D
    ring
  · intro x _ _
    exact mul_nonneg hD (mul_nonneg (mul_nonneg (μ.nonneg x) (Real.exp_pos _).le) (Real.exp_pos _).le)


/-- Uniform growth of the complex comparison over arbitrary subsets of the support. -/
theorem J_total {k : ℕ} (i : Fin k) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hε' : ε ≤ 1) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ w c r : ℂ, ‖1-w‖ ≤ 1+ε → ‖w‖ ≤ L → ‖c‖ ≤ L → ‖r‖ ≤ L →
      ∀ μ : FinitePrior Alt, Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ S : Finset μ.indices, (∑ x ∈ S, derivativeWeight i A μ x * ‖J i A w c r x‖) ≤
        (1+A)^(9:ℝ) * envelopeConstant τ 9 0 * Real.exp (((1+ε)^2-1)*A^2/(2*τ)) * A^(k+4) := by
  filter_upwards [comparison_envelope i hε L, eventually_ge_atTop (1:ℝ)] with A hk hA
  have hAp := zero_lt_one.trans_le hA
  intro w c r hw hw' hc hr μ hN S
  simp_rw [derivativeWeight_J i hAp]
  rw [← Finset.sum_div]
  refine le_trans ?_ (envelope_total i hτ hA (by norm_num) le_rfl hε' μ hN S)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hk w c r hw hw' hc hr x) (μ.nonneg x)) (N_pos i hAp μ).le

end CLRT.Scale
