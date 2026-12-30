module

public import CLRT.SpectralGapPicone
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Scale

variable {C lam : ℝ} {g : ℝ → ℝ}

private theorem density_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y^2)/2)) (-x*Real.exp (-(x^2)/2)) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 2).exp using 1
  ring

/-- The weighted derivative in `eq:profile`, including the endpoint. -/
theorem spectral_flux (hg : ContDiff ℝ 2 g)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x) :
    ∀ x ∈ Icc (0:ℝ) C, HasDerivAt (fun y => Real.exp (-(y^2)/2) * deriv g y)
      (-2 * lam * Real.exp (-(x^2)/2) * g x) x := by
  intro x hx
  convert (density_deriv x).fun_mul (hg.differentiable_deriv_two x).hasDerivAt using 1
  linear_combination -Real.exp (-(x^2)/2) * he x hx


namespace Sign

def energy (g : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in a..b, Real.exp (-(x^2)/2) * (g x)^2

theorem energy_pos {a b x : ℝ} (hab : a < b) (hg : Continuous g)
    (hx : x ∈ Icc a b) (h : g x ≠ 0) : 0 < energy g a b :=
  intervalIntegral.integral_pos hab (by fun_prop)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    ⟨x,hx,mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero h)⟩

theorem energy_identity {a b : ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ C)
    (hl : g a = 0 ∨ deriv g a = 0) (hr : g b = 0) :
    energy (deriv g) a b = 2*lam * energy g a b := by
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => Real.exp (-(y^2)/2) * deriv g y * g y)
        (Real.exp (-(x^2)/2)*(deriv g x)^2 -
          2*lam*(Real.exp (-(x^2)/2)*(g x)^2)) x := by
    rw [uIcc_of_le hab] at hx
    have h := spectral_flux hg he x ⟨ha.trans hx.1,hx.2.trans hb⟩
    convert h.fun_mul (hg.differentiable (by norm_num) x).hasDerivAt using 1
    ring
  have hi := gap_integrable _ (hg.continuous_deriv (by norm_num)) a b
  have hj := (gap_integrable _ hg.continuous a b).const_mul (2*lam)
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul] at hu
  apply sub_eq_zero.mp
  unfold energy
  rw [hu]
  rcases hl with h|h <;> simp [hr,h]


/-- Both endpoints are distinct in value. The positive weighted derivative
energy thus forces a strictly positive eigenvalue in `eq:profile`. -/
theorem eigenvalue_pos (hC : 0 < C) (hg : ContDiff ℝ 2 g)
    (h0 : g 0 = 1) (hlf : deriv g 0 = 0) (hr : g C = 0)
    (he : ∀ x ∈ Icc (0:ℝ) C, deriv (deriv g) x - x * deriv g x = -2 * lam * g x) :
    0 < lam := by
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope g (deriv g) hC hg.continuous.continuousOn
    (fun y _ => (hg.differentiable (by norm_num) y).hasDerivAt)
  rw [h0,hr] at hx'
  have hne : deriv g x ≠ 0 := hx'.trans_ne (by simp [hC.ne'])
  have h₁ := energy_pos hC (hg.continuous_deriv (by norm_num)) (Ioo_subset_Icc_self hx) hne
  have h₂ := energy_pos hC hg.continuous (left_mem_Icc.mpr hC.le) (h0.trans_ne one_ne_zero)
  rw [energy_identity hg he le_rfl hC.le le_rfl (.inr hlf) hr] at h₁
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h₁ h₂.le) (by norm_num)

theorem no_gap {a b M : ℝ} (hl : 1+2*lam < M) (hab : a ≤ b)
    (hp : 0 < energy g a b ∨ 0 < energy (deriv g) a b)
    (he : energy (deriv g) a b = 2*lam * energy g a b) :
    ¬ gapInequality M g a b := by
  have hn : 0 ≤ energy g a b := intervalIntegral.integral_nonneg hab
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have h : 0 < energy g a b := hp.elim id fun hg => hn.lt_of_ne fun h =>
    (by rw [he,← h,mul_zero] at hg; exact (lt_irrefl _ hg))
  change ¬ (M-1) * energy g a b ≤ energy (deriv g) a b
  rw [he, not_le]
  exact mul_lt_mul_of_pos_right (by linarith only [hl]) h

end Sign
end CLRT.Scale

