module

public import CLRT.Sector
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# The amplitude and rotation on the positive half of the arc

Appendix B.1, `eq:continuation-sectors`. Above any fixed positive
threshold for R u the second endpoint is uniformly large. Below a
sufficiently small threshold the phase rotation is uniformly small.
-/

@[expose] public section
noncomputable section

open Set Filter Real
namespace CLRT.Sector

/-- `eq:continuation-sectors`. On the part of the arc where R u is
bounded below, exponential growth dominates the power of R. -/
theorem amp_large (n : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc 0 (π/2), ε ≤ R*u → K*R^(n+1) ≤ amp n R u := by
  have hc : 0 < √(2/π) := by positivity
  have hl := tendsto_exp_mul_div_rpow_atTop (↑((n+1)+(n+2) : ℕ)) (ε/π) (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ), hl.eventually (eventually_ge_atTop (K/√(2/π)))]
    with R hR hb
  rintro u ⟨hu,hu'⟩ hε'
  have he : ε/π * R ≤ R^2 * Real.sin u / 2 := by
    calc
      _ ≤ (R*u)/π * R := by gcongr
      _ = R^2 * (2/π*u) / 2 := by ring
      _ ≤ _ := by gcongr; exact Real.mul_le_sin hu hu'
  rw [Real.rpow_natCast, pow_add, div_le_div_iff₀ hc (by positivity)] at hb
  rw [amp, le_div_iff₀ (by positivity), mul_assoc]
  exact hb.trans (by rw [mul_comm _ (√(2/π))]; gcongr)

private theorem phase_bound (n : ℕ) {R u : ℝ}
    (hR : 1 ≤ R) (hu : 0 ≤ u) (hs : R*u ≤ 1) :
    |phase n R u| ≤ R*u * ((n:ℝ)+1) := by
  have h₁ := le_mul_of_one_le_left hu hR
  have h₂ : 0 ≤ R*u := hu.trans h₁
  have h₃ : 0 ≤ (n:ℝ)*u := by positivity
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  unfold phase
  rw [abs_le]
  constructor
  · have hc := mul_nonneg (sq_nonneg R) (sub_nonneg.mpr (Real.cos_le_one u))
    linarith
  · have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := u)) (sq_nonneg R)
    have hh := mul_le_of_le_one_right h₂ hs
    linarith

/-- `eq:continuation-sectors`. For small R u the chord bound gives
the required control with the explicit choice ε = min(δ,1). -/
theorem rotate_small (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 1 ≤ R → ∀ u : ℝ, 0 ≤ u → R*u ≤ ε →
      ‖rotate n R u - 1‖ ≤ δ := by
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro R hR u hu hs
  obtain ⟨hδ',h₁⟩ := le_min_iff.mp hs
  have hphase : (-(phase n R u : ℂ) / ((n:ℂ)+1)) =
      ((-phase n R u / ((n:ℝ)+1) : ℝ) : ℂ) := by push_cast; rfl
  rw [rotate, max_eq_left hu, hphase, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_trans ?_ hδ')
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (n:ℝ)+1),
    div_le_iff₀ (by positivity)]
  exact phase_bound n hR hu h₁

end CLRT.Sector
