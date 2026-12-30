module

public import CLRT.SectorMiddleGeometry
public import CLRT.SectorContourDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter Set Real
open scoped ComplexConjugate
namespace CLRT.Sector
open Complex (I)

variable {d a b q : ℂ} {R t : ℝ}

/-- The initial displacement in `eq:continuation-sectors` rotates the squared phase to 1/4. -/
theorem initial_displacement (hq : ‖q‖ = 1) (hr : 0 ≤ q.re) (hi : 0 ≤ q.im) :
    ‖(conj q)^2/4‖ = 1/4 ∧ ((conj q)^2/4).im ≤ 0 ∧
    q^2 * ((conj q)^2/4) = 1/4 ∧ 0 ≤ (q^2).im := by
  have hq' : q * conj q = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hq]
    simp
  refine ⟨by simp [norm_pow,hq],?_,?_,?_⟩
  · simp [sq, Complex.div_ofNat_im, Complex.mul_im]
    nlinarith
  · rw [← mul_div_assoc,← mul_pow,hq',one_pow]
  · simp [sq,Complex.mul_im]
    positivity


private theorem phase_lower (hd : q^2*d = 1/4) (hi : 0 ≤ (q^2).im)
    (hab : middleEdge d a b) (ht : t ∈ Icc (0:ℝ) 1) :
    1/4 + min 0 (q^2).re ≤ (q^2 * (a + t*(b-a))).re := by
  obtain ⟨_,x,hx,y,hy,_,he⟩ := middle_coordinates hab ht
  have hx' : min 0 (q^2).re ≤ (q^2).re*x := by
    rcases le_total 0 (q^2).re with h|h
    · exact (min_le_left _ _).trans (mul_nonneg h hx.1)
    · exact (min_le_right _ _).trans (by nlinarith [hx.2])
  rw [he,mul_sub,mul_add,hd,← mul_assoc _ (y:ℂ)]
  simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_im,mul_zero,sub_zero,mul_one,zero_add,zero_sub,sub_neg_eq_add]
  linarith [mul_nonneg hi hy.1]

/-- On all three edges the real exponent is at least R²/8 below the
larger of the two endpoint exponents in `eq:continuation-sectors`. -/
theorem middle_exp (hd : q^2*d = 1/4) (hi : 0 ≤ (q^2).im)
    (hab : middleEdge d a b) (ht : t ∈ Icc (0:ℝ) 1) (R : ℝ) :
    let z := (R:ℂ)*q
    ‖Complex.exp (-(z^2)*(a + t*(b-a))/2)‖ ≤
      Real.exp (-(R^2)/8) * (1 + ‖Complex.exp (-(z^2)/2)‖) := by
  dsimp only
  rw [Complex.norm_exp,Complex.norm_exp,mul_pow,← Complex.ofReal_pow,
    neg_mul,mul_assoc,Complex.div_ofNat_re,Complex.div_ofNat_re,
    Complex.neg_re,Complex.neg_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have hl := mul_le_mul_of_nonneg_left (phase_lower hd hi hab ht) (sq_nonneg R)
  rcases le_total 0 (q^2).re with h|h
  · rw [min_eq_left h] at hl
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_right (Real.exp_pos _).le))
    rw [Real.exp_le_exp]
    linarith
  · rw [min_eq_right h] at hl
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith


/-- Absolute value of the endpoint coefficient in `eq:continuation-sectors`. -/
theorem lambda_norm (n : ℕ) {z : ℂ} :
    ‖lambda n z‖ = √(2/π) * ‖Complex.exp (-(z^2)/2)‖ / ‖z‖^(n+2) := by
  have he : ‖Complex.exp (((π:ℂ)*((n:ℂ)+3)/2)*I)‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I (π*((n:ℝ)+3)/2) using 1
    push_cast
    rfl
  rw [lambda,norm_div,norm_mul,norm_mul,he,mul_one,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem weighted_exp (n : ℕ) {z : ℂ} (hR : 1 ≤ ‖z‖) :
    √(2/π) * (1 + ‖Complex.exp (-(z^2)/2)‖) ≤
      (1 + √(2/π)) * ‖z‖^(n+2) * (1 + ‖lambda n z‖) := by
  have h1 := one_le_pow₀ hR (n := n+2)
  have he : ‖z‖^(n+2) * ‖lambda n z‖ = √(2/π) * ‖Complex.exp (-(z^2)/2)‖ := by
    rw [lambda_norm,mul_div_cancel₀ _ (by linarith)]
  rw [mul_add,mul_one,mul_assoc,mul_add _ 1,mul_one,he,mul_add]
  apply add_le_add
  · exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) h1)
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))


private theorem decays (n : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, K * R^(n+3) * Real.exp (-(R^2)/8) ≤ ε := by
  have h := tendsto_exp_mul_div_rpow_atTop (↑(n+3:ℕ)) (1/8) (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop (K/ε)),
    eventually_ge_atTop (1:ℝ)] with R hi hR
  have hr := zero_lt_one.trans_le hR
  rw [Real.rpow_natCast,div_le_div_iff₀ hε (by positivity)] at hi
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply hi.trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ hε.le
  rw [Real.exp_le_exp]
  nlinarith

/-- Control a polynomial factor times the uniform contour bound
relative to the two leading terms in `eq:continuation-sectors`. -/
theorem absorb_exp (n : ℕ) {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R →
      √(2/π) * ‖z‖ * (K * (Real.exp (-(R^2)/8) * (1 + ‖Complex.exp (-(z^2)/2)‖))) ≤
        ε * (1 + ‖lambda n z‖) := by
  filter_upwards [decays n hε (K*(1+√(2/π))),eventually_ge_atTop (1:ℝ)] with R hd hR
  intro z hz
  have hi := weighted_exp n (show 1 ≤ ‖z‖ by rwa [hz])
  rw [hz] at hi ⊢
  have hr := zero_lt_one.trans_le hR
  calc
    _ = (K * R * Real.exp (-(R^2)/8)) * (√(2/π) * (1 + ‖Complex.exp (-(z^2)/2)‖)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hi (show 0 ≤ K * R * Real.exp (-(R^2)/8)
        by positivity)).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      convert hd using 1
      rw [show n+3=n+2+1 by omega,pow_succ]
      ring

end CLRT.Sector

