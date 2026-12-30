module

public import CLRT.KummerGrowthDuhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform perturbation estimates for the differential equation of
`eq:Kummerbound` on a bounded right half-disk. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

variable {V A : ℂ → ℂ} {b T D H : ℝ} {z t : ℂ}

private theorem sinh_bound (hz : 0 ≤ z.re) : ‖Complex.sinh z‖ ≤ Real.exp z.re := by
  rw [Complex.sinh, norm_div,Complex.norm_two,div_le_iff₀ (by norm_num)]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith only [Real.exp_le_exp.mpr (neg_le_self hz)]

theorem cosh_bound (hb : 0 ≤ b) (hz : 0 ≤ z.re) :
    ‖Complex.cosh (b*z)‖ ≤ Real.exp (b * z.re) := by
  rw [Complex.cosh, norm_div,Complex.norm_two,div_le_iff₀ (by norm_num)]
  apply (norm_add_le _ _).trans
  simp only [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [Real.exp_le_exp.mpr (neg_le_self (mul_nonneg hb hz))]

theorem cosh_lower (hz : 1 ≤ b * z.re) :
    Real.exp (b * z.re) / 4 ≤ ‖Complex.cosh (b*z)‖ := by
  rw [Complex.cosh,norm_div,Complex.norm_two,le_div_iff₀ (by norm_num)]
  have h := norm_sub_norm_le (Complex.exp (b*z)) (-Complex.exp (-(b*z)))
  rw [sub_neg_eq_add,norm_neg] at h
  simp only [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  have he : Real.exp (-(b * z.re)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hz])
  linarith only [h,he,Real.add_one_le_exp (b * z.re),hz]

private theorem integrand_bound (hb : 0 ≤ b) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (ha : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖A z‖ ≤ D)
    (hu : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖V z‖ ≤ H * Real.exp (b * z.re))
    (ht : ‖t‖ ≤ T) (hr : 0 ≤ t.re) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖Complex.sinh (b * (t - x*t)) * A (x*t) * V (x*t) * t‖ ≤
      D * T * H * Real.exp (b * t.re) := by
  have hn : ‖(x:ℂ)*t‖ ≤ T := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans ht
  have hs : 0 ≤ ((x:ℂ)*t).re := by
    simpa [Complex.mul_re] using mul_nonneg hx.1 hr
  have hpos : 0 ≤ ((b:ℂ) * (t-x*t)).re := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.sub_re]
    exact mul_nonneg hb (sub_nonneg.mpr (mul_le_of_le_one_left hr hx.2))
  rw [norm_mul,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (sinh_bound hpos) (ha _ hn hs)
    (norm_nonneg _) (Real.exp_pos _).le) (hu _ hn hs) (norm_nonneg _) (by positivity))
    ht (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show Real.exp ((b:ℂ) * (t-x*t)).re * D *
      (H * Real.exp (b * ((x:ℂ)*t).re)) * T =
      D*T*H*(Real.exp ((b:ℂ) * (t-x*t)).re * Real.exp (b * ((x:ℂ)*t).re)) by ring,
    ← Real.exp_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    zero_mul, sub_zero]
  ring_nf

private theorem error_le (hV : Differentiable ℂ V) (hD : Differentiable ℂ (deriv V))
    (h₀ : V 0 = 1) (h₁ : deriv V 0 = 0) (ha : Continuous A)
    (he : ∀ z, deriv (deriv V) z = ((b:ℂ)^2 + A z) * V z)
    (hb : 0 ≤ b) (hd : 0 ≤ D) (hH : 0 ≤ H)
    (ha' : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖A z‖ ≤ D)
    (hu : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖V z‖ ≤ H * Real.exp (b * z.re))
    (ht : ‖t‖ ≤ T) (hr : 0 ≤ t.re) :
    b * ‖V t - Complex.cosh (b*t)‖ ≤ D * T * H * Real.exp (b * t.re) := by
  have hi := congrArg norm (duhamel hV hD h₀ h₁ ha he t)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb] at hi
  rw [hi]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    D * T * H * Real.exp (b*t.re)) ?_).trans_eq (by simp)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  exact integrand_bound hb hd hH ha' hu ht hr ⟨hx.1.le,hx.2⟩

private theorem uniform_bound (hV : Differentiable ℂ V) (hD : Differentiable ℂ (deriv V))
    (h₀ : V 0 = 1) (h₁ : deriv V 0 = 0) (ha : Continuous A)
    (he : ∀ z, deriv (deriv V) z = ((b:ℂ)^2 + A z) * V z)
    (hb : 0 < b) (hd : 0 ≤ D) (hT : 0 ≤ T) (hbig : 2*D*T ≤ b)
    (ha' : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖A z‖ ≤ D) :
    ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖V z‖ ≤ 2 * Real.exp (b * z.re) := by
  let K := closedBall (0:ℂ) T ∩ {z : ℂ | 0 ≤ z.re}
  let f := fun z : ℂ => ‖V z‖ / Real.exp (b * z.re)
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hn : K.Nonempty := ⟨0,mem_closedBall_self hT,by simp⟩
  have hf : Continuous f := hV.continuous.norm.div
    (continuous_const.mul Complex.continuous_re).rexp (fun _ => (Real.exp_pos _).ne')
  obtain ⟨u,hu,hm⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hu₁ : ‖u‖ ≤ T := by simpa [mem_closedBall] using hu.1
  have hu₂ : 0 ≤ u.re := hu.2
  have hmax (z : ℂ) (hz : ‖z‖ ≤ T) (hr : 0 ≤ z.re) :
      ‖V z‖ ≤ f u * Real.exp (b * z.re) :=
    (div_le_iff₀ (Real.exp_pos _)).mp
      (hm (show z ∈ K from ⟨by simpa [mem_closedBall] using hz,hr⟩))
  have hfe : 0 ≤ f u := div_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have h := error_le hV hD h₀ h₁ ha he hb.le hd hfe ha' hmax hu₁ hu₂
  rw [mul_assoc (D*T),show f u * Real.exp (b*u.re) = ‖V u‖ from
    div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h
  have hh : f u ≤ 2 := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    apply le_of_mul_le_mul_left _ hb
    linarith only [h,mul_le_mul_of_nonneg_right hbig (norm_nonneg (V u)),
      mul_le_mul_of_nonneg_left (cosh_bound hb.le hu₂) hb.le,
      mul_le_mul_of_nonneg_left (norm_sub_norm_le (V u) (Complex.cosh (b*u))) hb.le]
  exact fun z hz hr => (hmax z hz hr).trans
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)

/-- `eq:Kummerbound`. A bounded perturbation changes the growing solution
by at most a constant divided by the positive frequency b, relative to the
exponential envelope, once b is at least twice the perturbation bound times T. -/
theorem perturbation (hV : Differentiable ℂ V) (hD : Differentiable ℂ (deriv V))
    (h₀ : V 0 = 1) (h₁ : deriv V 0 = 0) (ha : Continuous A)
    (he : ∀ z, deriv (deriv V) z = ((b:ℂ)^2 + A z) * V z)
    (hb : 0 < b) (hd : 0 ≤ D) (hT : 0 ≤ T) (hbig : 2*D*T ≤ b)
    (ha' : ∀ z : ℂ, ‖z‖ ≤ T → 0 ≤ z.re → ‖A z‖ ≤ D)
    (ht : ‖t‖ ≤ T) (hr : 0 ≤ t.re) :
    ‖V t - Complex.cosh (b*t)‖ ≤ (2*D*T)/b * Real.exp (b*t.re) := by
  have hu := uniform_bound hV hD h₀ h₁ ha he hb hd hT hbig ha'
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc,mul_div_cancel₀ _ hb.ne',show 2*D*T = D*T*2 by ring]
  exact error_le hV hD h₀ h₁ ha he hb.le hd (by norm_num) ha' hu ht hr

end CLRT.Kummer
