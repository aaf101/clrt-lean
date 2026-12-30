module

public import CLRT.SectorGrowth
public import CLRT.SectorWave
public import CLRT.SectorBasic
public import CLRT.ArcCenter

/-!
# Uniform control of the moving center

Appendix B.1, `eq:continuation-sectors`. If the phase is significant,
the amplitude suppresses the positive semiaxis defining the center.
At the endpoint the same bound suppresses even R times that semiaxis.
-/

@[expose] public section
noncomputable section

open Set Filter Real
namespace CLRT.Sector

private theorem center_small (n : ℕ) {α Y : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc 0 (π/2), ε ≤ R*u →
      R * arcCenter n α (amp n R u) ≤ η := by
  filter_upwards [amp_large n hε ((η^(n+1))⁻¹), eventually_gt_atTop (0 : ℝ)] with R h hR
  intro u hu hu'
  have hL := (amp_pos n hR u).le
  have hmass := arcCenter_bound n hα hY he hL
  have hy := (arcCenter_spec n hα hY he hL).1.1
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) hη.le
  rw [mul_pow, ← mul_one (η^n.succ), ← inv_mul_le_iff₀ (pow_pos hη n.succ)]
  rw [← mul_assoc, mul_comm _ ((arcCenter n α (amp n R u))^(n+1))]
  exact (mul_le_mul_of_nonneg_left (h u hu hu') (pow_nonneg hy.le _)).trans hmass

/-- `lem:exact`, after `eq:continuation-sectors`. The rotated center
approaches the positive center uniformly along the entire arc. -/
theorem near (n : ℕ) {α Y : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ u ∈ Icc (-(π/2)) (π/2),
      ‖rotate n R u - 1‖ * arcCenter n α (amp n R u) ≤ η := by
  obtain ⟨ε,hε,hrot⟩ := rotate_small n (div_pos hη hY)
  filter_upwards [center_small n hα hY he hη hε, eventually_ge_atTop (2:ℝ)] with R h hR
  intro u hu
  rcases le_total u 0 with hl | hr
  · rw [rotate_left n R hl, sub_self, norm_zero, zero_mul]
    exact hη.le
  have hy := (arcCenter_spec n hα hY he (amp_pos n (by linarith : 0 < R) u).le).1
  rcases le_total (R*u) ε with hs | hs
  · exact (mul_le_mul (hrot R (by linarith) u hr hs) hy.2 hy.1.le
      (div_pos hη hY).le).trans_eq (div_mul_cancel₀ _ hY.ne')
  have hnorm : ‖rotate n R u - 1‖ ≤ R := by
    refine (norm_sub_le _ _).trans ?_
    rw [rotate_norm, norm_one]
    linarith
  exact (mul_le_mul_of_nonneg_right hnorm hy.1.le).trans (h u ⟨hr,hu.2⟩ hs)

/-- `lem:exact`. At the negative endpoint the positive center
shrinks faster than the reciprocal observation radius. -/
theorem far (n : ℕ) {α Y : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : 0 < Y) (he : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, R * arcCenter n α (amp n R (π/2)) ≤ η := by
  filter_upwards [center_small n hα hY he hη Real.pi_div_two_pos,
    eventually_ge_atTop (1:ℝ)] with R h hR
  exact h _ ⟨Real.pi_div_two_pos.le, le_rfl⟩
    (le_mul_of_one_le_left Real.pi_div_two_pos.le hR)

end CLRT.Sector
