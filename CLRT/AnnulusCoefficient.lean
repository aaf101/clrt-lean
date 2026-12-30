module
public import CLRT.Rates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Appendix F.1, `sec:rapid`. Taylor coefficients at the limiting boundary. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

/-- Subtract the constant even in the zeroth coefficient. This makes the
Mellin integrals converge at zero and does not affect the positive orders. -/
def coeff (z : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun a => Scalar.ratio a z - 1
  | j+1 => fun a => (j * coeff z j a - a/2 * deriv (coeff z j) a) / ((j:ℝ)+1)

theorem analytic (z : ℝ) (j : ℕ) (x : ℝ) : AnalyticAt ℝ (coeff z j) x := by
  induction j with
  | zero =>
    simp only [coeff,Scalar.ratio]
    exact ((((analyticAt_id.pow 2).neg.div_const).rexp).mul
      (Real.analyticAt_cosh.comp (analyticAt_id.mul analyticAt_const))).sub analyticAt_const
  | succ j ih =>
    rw [coeff]
    exact ((analyticAt_const.mul ih).sub (analyticAt_id.div_const.mul ih.deriv)).div_const

private theorem even_factor {f : ℝ → ℝ} (hf : ∀ a, AnalyticAt ℝ f a)
    (he : ∀ a, f (-a) = f a) (hz : f 0 = 0) :
    ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ (∀ a, g (-a) = g a) ∧
      (∀ a, f a = a^2*g a) ∧ deriv (deriv f) 0 = 2*g 0 := by
  have hd : deriv f 0 = 0 := by
    have h := (hf (-0)).differentiableAt.hasDerivAt.comp 0 (hasDerivAt_id' (0:ℝ)).neg
    rw [neg_zero,show f ∘ (fun x => -x) = f from funext he] at h
    linarith [h.deriv]
  let g := dslope (dslope f 0) 0
  have hg (x : ℝ) : AnalyticAt ℝ g x := ((hf x).dslope 0).dslope 0
  have h (x : ℝ) : f x = x^2*g x := by
    have h₁ := sub_smul_dslope f 0 x
    have h₂ := sub_smul_dslope (dslope f 0) 0 x
    simp only [smul_eq_mul,sub_zero,hz,dslope_same,hd] at h₁ h₂
    rw [sq,mul_assoc,show x*g x = _ from h₂,h₁]
  refine ⟨g,hg,?_,h,?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    exact mul_left_cancel₀ (pow_ne_zero 2 hx) (by rw [←neg_sq x,←h,he,h,neg_sq])
  · have h' : deriv f = fun x => 2*x*g x + x^2*deriv g x := by
      funext x
      have d := (((hasDerivAt_id' x).pow 2).mul (hg x).differentiableAt.hasDerivAt)
      rw [funext h]
      simpa [Pi.pow_def,Pi.mul_def,Pi.add_def] using d.deriv
    rw [h']
    have h₁ := (hasDerivAt_id' (0:ℝ)).const_mul 2
    have h₂ := (hg 0).differentiableAt.hasDerivAt
    have h₃ := (hg 0).deriv.differentiableAt.hasDerivAt
    simpa [Pi.pow_def,Pi.mul_def,Pi.add_def] using ((h₁.mul h₂).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul h₃)).deriv

/-- The leading value after division by a² is half the curvature of the sign mixture. -/
theorem factor_two (z : ℝ) :
    ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ (∀ a, g (-a) = g a) ∧
      (∀ a, coeff z 0 a = a^2*g a) ∧ g 0 = (z^2-1)/2 := by
  obtain ⟨g,hg,he,h,hc⟩ := even_factor (analytic z 0) (by simp [coeff,Scalar.ratio])
    (by simp [coeff,Scalar.ratio])
  refine ⟨g,hg,he,h,?_⟩
  have heq : deriv (coeff z 0) = deriv (fun a => Scalar.ratio a z) := by
    rw [coeff]; exact funext fun x => deriv_sub_const 1
  rw [heq,Rates.ratio_curvature] at hc
  linarith

theorem factor_four :
    ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ ∀ a, coeff 1 0 a = a^4*g a := by
  obtain ⟨g,hg,he,h,hc⟩ := factor_two 1
  obtain ⟨f,hf,_,hh,_⟩ := even_factor hg he (by simpa using hc)
  refine ⟨f,hf, fun a => ?_⟩
  rw [h,hh]
  ring

theorem factor {z : ℝ} {m : ℕ}
    (h : ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ ∀ a, coeff z 0 a = a^m*g a)
    (j : ℕ) : ∃ g : ℝ → ℝ, (∀ a, AnalyticAt ℝ g a) ∧ ∀ a, coeff z j a = a^m*g a := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨fun a => (j * g a - ((m:ℝ)*g a + a * deriv g a)/2) / ((j:ℝ)+1),fun a => ?_,?_⟩
    · exact ((analyticAt_const.mul (hg a)).sub (((analyticAt_const.mul (hg a)).add
        (analyticAt_id.mul (hg a).deriv)).div_const)).div_const
    intro a
    have hd := ((hasDerivAt_id' a).pow m).mul (hg a).differentiableAt.hasDerivAt
    have hp : a * ((m:ℝ)*a^(m-1)) = m*a^m := by
      cases m with
      | zero => simp
      | succ m => simp [pow_succ]; ring
    rw [coeff,funext he]
    simp only [Pi.pow_def,Pi.mul_def,mul_one] at hd
    dsimp only
    rw [hd.deriv]
    linear_combination (norm := ring) -g a / 2 / ((j:ℝ)+1) * hp

end CLRT.Annulus
