module

public import CLRT.SectorContourAxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Complex Set
namespace CLRT.Sector.Contour

private theorem same {x y : ℂ} (he : x^2 = y^2)
    (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (hi : (0 ≤ x.im ∧ 0 ≤ y.im) ∨ (x.im ≤ 0 ∧ y.im ≤ 0)) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  rw [neg_re] at h₁
  rw [neg_im] at h₂
  apply Complex.ext
  · linarith
  · rcases hi with h|h <;> linarith [h.1,h.2]

private theorem same_pos {x y : ℂ} (he : x^2 = y^2)
    (hx : 0 ≤ x.re) (hy : 0 < y.re) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  rw [h,neg_re] at hx
  linarith

theorem join_size {p : ℂ} (hp : ‖p‖ = 1) : ‖p^2/4‖ = 1/4 := by
  rw [norm_div,norm_pow,hp,one_pow,Complex.norm_ofNat]

theorem join_im {p : ℂ} (hr : 0 ≤ p.re) (hi : p.im ≤ 0) : (p^2/4).im ≤ 0 := by
  rw [Complex.div_ofNat_im,sq,mul_im]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hi)
    (mul_nonpos_of_nonpos_of_nonneg hi hr)) (by norm_num)


theorem join_start {p d : ℂ} (hp : ‖p‖ = 1) (hr : 0 ≤ p.re) (hi : p.im ≤ 0)
    (hd : d = p^2/4) :
    angle (low d) (high (1-d)) = angle (axisX p (1/2)) (axisY p (1/2)) := by
  have hs : d.im ≤ 0 := hd.symm ▸ join_im hr hi
  have h₁ : (axisX p (1/2))^2 = d := by
    rw [hd,axisX]; push_cast; ring
  have h₂ := (diff_axisY hp (t := 1/2) (by constructor <;> norm_num)).2
  have h₃ : low d = axisX p (1/2) := by
    apply same ((low_sq _).trans h₁.symm) (low_sign hs).1
    · simpa [axisX] using mul_nonneg hr (by norm_num : (0:ℝ) ≤ 1/2)
    · right
      exact ⟨(low_sign hs).2,by simpa [axisX] using
        mul_nonpos_of_nonpos_of_nonneg hi (by norm_num : (0:ℝ) ≤ 1/2)⟩
  have h₄ : high (1-d) = axisY p (1/2) := by
    refine same_pos ?_ (high_sign (by simpa using hs : 0 ≤ (1-d).im)).1 h₂
    rw [high_sq,axisY,sqrt_sq,h₁]
  rw [h₃,h₄]

theorem join_final {p d : ℂ} (hp : ‖p‖ = 1) (hr : 0 ≤ p.re) (hi : p.im ≤ 0)
    (hd : d = p^2/4) :
    angle (low (1+d)) (high (1-(1+d))) =
      angle (axisY (I*p) (1/2)) (axisX (I*p) (1/2)) := by
  have hs : d.im ≤ 0 := hd.symm ▸ join_im hr hi
  have hp' : ‖I*p‖ = 1 := by simp [hp]
  have hr' : 0 ≤ (I*p).re := by simpa using hi
  have hi' : 0 ≤ (I*p).im := by simpa using hr
  have h₁ : (axisX (I*p) (1/2))^2 = -d := by
    rw [hd,axisX,mul_pow,mul_pow,I_sq]; push_cast; ring
  have h₂ := (diff_axisY hp' (t := 1/2) (by constructor <;> norm_num)).2
  have h₃ : high (-d) = axisX (I*p) (1/2) := by
    have ha := high_sign (by simpa using hs : 0 ≤ (-d).im)
    apply same ((high_sq _).trans h₁.symm) ha.1
    · rw [axisX,mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero]
      exact mul_nonneg hr' (by norm_num)
    · left
      refine ⟨ha.2,?_⟩
      rw [axisX,mul_im,ofReal_im,ofReal_re,mul_zero,zero_add]
      exact mul_nonneg hi' (by norm_num)
  have h₄ : low (1+d) = axisY (I*p) (1/2) := by
    refine same_pos ?_ (low_sign (by simpa using hs : (1+d).im ≤ 0)).1 h₂
    rw [low_sq,axisY,sqrt_sq,h₁,sub_neg_eq_add]
  rw [show 1-(1+d) = -d by ring,h₃,h₄]

end CLRT.Sector.Contour
