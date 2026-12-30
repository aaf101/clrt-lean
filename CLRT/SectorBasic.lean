module

public import CLRT.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology Set Real
namespace CLRT.Sector

/-- The specific consequence of `eq:continuation-sectors` needed for
`lem:exact`. The two retained terms are the radial CDF and the endpoint
contribution. Multiplication by w^(n+1) removes all branch choices in X.
Only upper semicircles and a relative o(1) remainder are needed. -/
def Estimate (n : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
    ∀ u ∈ Icc (-(π/2)) (π/2), ∀ w : ℂ, ‖w‖ ≤ K →
      ‖ellipsoid n (point R u,w) - radialCDF n w - lambda n (point R u) * w^(n+1)‖
        ≤ ε * ((1 + ‖lambda n (point R u)‖) * ‖w‖^(n+1))

theorem grid_atTop (n : ℕ) : Tendsto (radius n) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  refine tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by positivity)) ?_
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

theorem point_start (R : ℝ) : point R (-(π/2)) = R := by
  simp only [point, Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [show (π:ℂ)/4 + -((π:ℂ)/2)/2 = 0 by ring]
  simp

theorem point_end (R : ℝ) : point R (π/2) = R * Complex.I := by
  simp only [point,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [show (π:ℂ)/4 + (π:ℂ)/2/2 = π/2 by ring, Complex.exp_pi_div_two_mul_I]


theorem amp_pos (n : ℕ) {R : ℝ} (hR : 0 < R) (u : ℝ) : 0 < amp n R u := by
  unfold amp
  positivity

theorem wave_norm (n : ℕ) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    ‖wave n R u‖ = amp n R u := by
  simp [wave, Complex.norm_exp, abs_of_pos (amp_pos n hR u)]

theorem rotate_norm (n : ℕ) (R u : ℝ) : ‖rotate n R u‖ = 1 := by
  have he : (-(phase n R (max u 0) : ℂ) / ((n:ℂ)+1)) =
      ↑(-phase n R (max u 0) / ((n:ℝ)+1)) := by push_cast; rfl
  rw [rotate,he]
  exact Complex.norm_exp_ofReal_mul_I _

theorem amp_left (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc (-(π/2)) 0, amp n R u ≤ δ := by
  have ht : Tendsto (fun R : ℝ => √(2/π) / R^(n+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with R h hR
  rintro u ⟨hl,hu⟩
  refine le_trans ?_ h.le
  unfold amp
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le hu (by linarith [Real.pi_pos]))) (by norm_num)

end CLRT.Sector
