module

public import CLRT.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open Filter Topology
namespace CLRT.Scale

/-- Admissible radius of the exponential perturbation in Appendix B.3.
It is independent of the prior, the polynomial degree and the scale. -/
def margin (τ δ : ℝ) := min (τ/4) ((τ*δ^2/8) / (2+2/τ))

theorem margin_pos {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : 0 < margin τ δ :=
  lt_min (by positivity) (by positivity)

private theorem square_gap {A R τ δ : ℝ} (hA : 0 < A)
    (hδ : 0 < δ) (hR : δ ≤ |R/A - 1/τ|) :
    δ^2 * A^2 ≤ (R - A/τ)^2 := by
  have hd : δ * A ≤ |R - A / τ| := by
    rw [show R / A - 1 / τ = (R - A/τ) / A by field_simp,
      abs_div, abs_of_pos hA, le_div_iff₀ hA] at hR
    exact hR
  have hs := pow_le_pow_left₀ (mul_nonneg hδ.le hA.le) hd 2
  rwa [sq_abs, mul_pow] at hs

private theorem penalty_margin {A R τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hA : 0 < A) (hs : δ ≤ |R/A - 1/τ|) :
    A*R + margin τ δ * A^2 + 2 * margin τ δ * A * R ≤
      τ*R^2/2 + A^2/(2*τ) - τ*δ^2/8*A^2 := by
  have hη := margin_pos hτ hδ
  have h₀ : A*R = τ*R^2/2 + A^2/(2*τ) - τ/2*(R-A/τ)^2 := by
    field_simp
    ring
  have h₁ : 2*A*R ≤ (R-A/τ)^2 + (1+2/τ)*A^2 := by
    have h : (2/τ)*A^2 = 2 * A * (A/τ) := by ring
    rw [add_mul, h]
    nlinarith only [sq_nonneg (R-A/τ-A)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hη.le
  have h₃ := mul_le_mul_of_nonneg_right (show margin τ δ ≤ τ/4 from min_le_left _ _)
    (sq_nonneg (R-A/τ))
  have h₄ : margin τ δ * (2+2/τ) ≤ τ*δ^2/8 :=
    (le_div_iff₀ (by positivity : 0 < 2+2/τ)).mp (min_le_right _ _)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg A)
  have h₆ := mul_le_mul_of_nonneg_left (square_gap hA hδ hs) hτ.le
  linarith only [h₀,h₂,h₃,h₅,h₆]

private theorem absorb_logs {A R η ε m C : ℝ} (k : ℕ) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hR : 0 ≤ R) (hε : ε ≤ η)
    (hsize : m + (↑(k+4):ℝ) + C ≤ η * A) :
    Real.log (1+A+R) * m + (Real.log A * (↑(k+4):ℝ)) + ((1+ε)*A*R + C*R/A) ≤
      A*R + η*A^2 + 2*η*A*R := by
  have h₀ := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (show 0 < 1+A+R by linarith)) hm
  have h₁ := mul_le_mul_of_nonneg_right (Real.log_le_self (zero_le_one.trans hA))
    (Nat.cast_nonneg (α := ℝ) (k+4))
  have h₂ := div_le_self (mul_nonneg hC hR) hA
  have h₃ := mul_le_mul_of_nonneg_right hε (mul_nonneg (zero_le_one.trans hA) hR)
  have h₄ := mul_le_mul_of_nonneg_right
    (show m + (↑(k+4):ℝ) ≤ η * A by linarith) (zero_le_one.trans hA)
  have h₅ := mul_le_mul_of_nonneg_right
    (show m + C ≤ η * A by linarith [Nat.cast_nonneg (α := ℝ) (k+4)]) hR
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

/-- The integrand in the bound following `eq:scale`. Real powers allow
all nonnegative polynomial degrees. -/
def envelope (m C ε A R : ℝ) :=
  (1+A+R)^m * Real.exp ((1+ε)*A*R + C*R/A)

private theorem envelope_le {A τ δ ε m C : ℝ} (k : ℕ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hA : 1 ≤ A) (hε : ε ≤ margin τ δ)
    (hsize : (m + (↑(k+4):ℝ) + C) / margin τ δ ≤ A)
    (x : Alt) (hs : δ ≤ |radius x/A - 1/τ|) :
    A^(k+4) * envelope m C ε A (radius x) ≤
      tilt τ x * Real.exp (A^2 / (2*τ)) * Real.exp (-(τ * δ^2/8) * A^2) := by
  have hsize' := (div_le_iff₀ (margin_pos hτ hδ)).mp hsize
  rw [mul_comm A] at hsize'
  have hAp := zero_lt_one.trans_le hA
  have hx := radius_pos x
  have h := (absorb_logs k hm hC hA hx.le hε hsize').trans (penalty_margin hτ hδ hAp hs)
  have hsq : radius x ^ 2 = x.a ^ 2 + x.b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [envelope, ← Real.rpow_natCast, Real.rpow_def_of_pos hAp,
    Real.rpow_def_of_pos (by positivity : 0 < 1+A+radius x), tilt, ← hsq,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  linarith only [h]

variable {k : ℕ}

/-- Appendix B.3, `eq:scale`. On separated subsets of means the weighted
tail is exponentially small in A², uniformly over all qualifying priors
and all perturbations ε at most the stated positive margin. -/
theorem envelope_tail (i : Fin k) {τ δ m C : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hm : 0 ≤ m) (hC : 0 ≤ C) :
    ∀ᶠ A : ℝ in atTop, ∀ (ε : ℝ), ε ≤ margin τ δ → ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ S : Finset μ.indices, (∀ x ∈ S, δ ≤ |radius x / A - 1/τ|) →
      (∑ x ∈ S, μ.weight x * envelope m C ε A (radius x)) / N i A μ ≤
        Real.exp (-(τ*δ^2/8) * A^2) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((m + (↑(k+4):ℝ) + C) / margin τ δ)] with A hA hsize
  have hAp := zero_lt_one.trans_le hA
  have hscale := pow_pos hAp (k+4)
  intro ε hε μ hN S hS
  rw [div_le_iff₀ (N_pos i hAp μ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le)
  rw [← mul_div_assoc, le_div_iff₀ hscale, mul_comm (Real.exp _), Z, tiltNormalizer,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) ?_)
  · intro x hx
    rw [mul_assoc (μ.weight x), mul_assoc (μ.weight x), mul_assoc (μ.weight x),
      mul_comm (envelope _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (envelope_le k hτ hδ hm hC hA hε hsize x (hS x hx))
      (μ.nonneg x)
  · intro x _ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (μ.nonneg x) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Appendix B.3 of `sec:escape`. This is the concentration conclusion for
the actual derivative weights Π, allowing both polynomial weighting and the
additional exponential exp(εAR+CR/A). -/
theorem weighted_concentration (i : Fin k) {τ δ m C : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hm : 0 ≤ m) (hC : 0 ≤ C) :
    ∀ᶠ A : ℝ in atTop, ∀ (ε : ℝ), ε ≤ margin τ δ → ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ S : Finset μ.indices, (∀ x ∈ S, δ ≤ |radius x / A - 1/τ|) →
      (∑ x ∈ S, derivativeWeight i A μ x * (1+A+radius x)^m *
        Real.exp (ε*A*radius x + C*radius x/A)) ≤ Real.exp (-(τ*δ^2/8) * A^2) := by
  filter_upwards [envelope_tail i hτ hδ hm hC, eventually_gt_atTop (0:ℝ)] with A h hA
  intro ε hε μ hN S hS
  refine le_trans ?_ (h ε hε μ hN S hS)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  have hR := radius_pos x
  have hp := Real.rpow_nonneg (show 0 ≤ 1+A+radius x by positivity) m
  rw [derivativeWeight, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (N_pos i hA μ).le
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (derivative_upper i (mul_pos hA hR)) (μ.nonneg x)) hp)
    (Real.exp_pos _).le).trans
  rw [envelope, show (1+ε)*A*radius x + C*radius x/A =
    A * radius x + (ε*A*radius x + C*radius x/A) by ring, Real.exp_add (A * radius x)]
  exact le_of_eq (by ring)

/-- The outside of the radial interval in `sec:escape` stays at a
fixed positive distance from the concentration point. -/
theorem outside_band {τ r : ℝ} (hτ : 0 < τ)
    (hr : r ∉ Set.Icc (1/(2*τ)) (2/τ)) : 1/(2*τ) ≤ |r-1/τ| := by
  have he : (1:ℝ)/τ = 2 * (1/(2*τ)) := by field_simp
  have hf : (2:ℝ)/τ = 4 * (1/(2*τ)) := by field_simp; ring
  by_contra! h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  apply hr
  constructor <;> linarith [show (0:ℝ) < 1/(2*τ) by positivity]

end CLRT.Scale
