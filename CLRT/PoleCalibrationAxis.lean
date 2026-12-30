module

public import CLRT.PoleCalibrationError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Scale

private theorem absorb {c x X L m : ℝ}
    (hx : 0 < x) (hl : x ≤ c+1) (hX : 1 ≤ X) (hL : 0 < L) (hm : 0 < m)
    (hs : L*|x-c| ≤ 1/2) (he : |(x-c) - x/X*m| ≤ L*((x-c)^2 + X⁻¹^2)) :
    |x-c| ≤ 2*(L+(c+1)*m)*X⁻¹ := by
  have hX' := zero_lt_one.trans_le hX
  have h₁ := abs_sub_abs_le_abs_sub (x-c) (x/X*m)
  rw [abs_of_pos (show 0 < x/X*m by positivity), div_eq_mul_inv] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg (x-c))
  rw [mul_assoc,← sq,sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (inv_nonneg.mpr hX'.le) (inv_le_one_of_one_le₀ hX)) hL.le
  have h₄ := mul_le_mul_of_nonneg_right hl (show 0 ≤ X⁻¹*m by positivity)
  rw [div_eq_mul_inv] at he
  linarith only [h₁.trans he,h₂,h₃,h₄]

private theorem refine_bound {c x X L B m : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hm : 0 < m)
    (ha : |x-c| ≤ B*X⁻¹) (he : |(x-c) - x/X*m| ≤ L*((x-c)^2 + X⁻¹^2)) :
    |(x-c) - m*c/X| ≤ (L*(B^2+1)+m*B)*X⁻¹^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,mul_pow] at hi
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (add_le_add_left hi _) hL.le)
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ m*X⁻¹ by positivity)
  rw [show x-c-m*c/X = (x-c-x/X*m) + (x-c)*(m*X⁻¹) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show 0 < m*X⁻¹ by positivity)]
  apply (add_le_add h₁ h₂).trans_eq
  ring


/-- The first two orders of `eq:calibration-large` on the real axis.
Convergence of the cutoff first absorbs the quadratic error, then
substitution of that estimate recovers the linear coefficient. -/
theorem pole_axis (n : ℕ) {α c : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      let x := axisCut n α X
      |x-c| ≤ B/X ∧ |(x-c) - ((n:ℝ)+1)*c/X| ≤ B/X^2 := by
  obtain ⟨L,hL,hl⟩ := pole_axis_error n hα hc he
  let m := (n:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  let B := 2*(L+(c+1)*m)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨max B (L*(B^2+1)+m*B),lt_max_of_lt_left hb,?_⟩
  have ht := axisCut_limit n hα hc he
  have hs : Tendsto (fun X => L*|axisCut n α X - c|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using ((ht.sub_const c).abs.const_mul L)
  filter_upwards [hl,hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (gt_mem_nhds (lt_add_one c)),eventually_ge_atTop 1,axisCut_eventually n hα]
    with X herr hsmall hup hX hu
  have ha := absorb hu.1 hup.le hX hL hm hsmall.le herr
  have hX' := zero_lt_one.trans_le hX
  have hr := refine_bound hX' hL hm ha herr
  rw [inv_pow,← div_eq_mul_inv] at hr
  rw [← div_eq_mul_inv] at ha
  exact ⟨ha.trans (div_le_div_of_nonneg_right (le_max_left _ _) hX'.le),
    hr.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end CLRT.Scale

