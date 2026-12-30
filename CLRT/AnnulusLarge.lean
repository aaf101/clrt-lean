module
public import CLRT.AnnulusCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Appendix F.1, `sec:rapid`. Independence of the limiting coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


private def P (z : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => fun t => ((1-z*t) * P z j t + t^3 * deriv (P z j) t)/(2*((j:ℝ)+1))

private theorem regular (z : ℝ) (j : ℕ) (a : ℝ) : AnalyticAt ℝ (P z j) a := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih =>
    rw [P]
    exact ((((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul ih).add
      ((analyticAt_id.pow 3).mul ih.deriv))).div_const

private theorem P_zero (z : ℝ) (j : ℕ) :
    P z j 0 = 1/(2^j*(j.factorial:ℝ)) := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    simp [P,ih,Nat.factorial_succ,pow_succ]
    field_simp

private def term (z : ℝ) (j : ℕ) (a : ℝ) :=
  exp (-a^2/2+a*z) * (a^2)^j * P z j a⁻¹

private theorem step (z : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ((j:ℝ)*term z j a - a/2 * deriv (term z j) a) / ((j:ℝ)+1) = term z (j+1) a := by
  have hd := hasDerivAt_id' a
  have hp : HasDerivAt (fun x : ℝ => (x^2)^j) (j * (a^2)^j * 2/a) a := by
    convert (hd.pow 2).pow j using 1
    cases j with
    | zero => simp
    | succ j => simp [pow_succ]; field_simp
  have he := (((hd.pow 2).neg.div_const 2).add (hd.mul_const z)).exp
  have ht := (regular z j a⁻¹).differentiableAt.hasDerivAt.comp a (hd.inv ha.ne')
  have hh := ((he.mul hp).mul ht).deriv
  simp only [Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.neg_def,Function.comp_def] at hh
  unfold term
  rw [hh,P,pow_succ]
  field_simp
  ring

private theorem term_diff (z : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ (term z j) a := by
  have hp := (regular z j a⁻¹).differentiableAt.comp a (differentiableAt_id.inv ha.ne')
  exact DifferentiableAt.mul (by fun_prop) hp

private theorem term_eq (z : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    coeff z j a = (term z j a + term (-z) j a) / 2 - if j = 0 then 1 else 0 := by
  induction j generalizing a with
  | zero =>
    simp [coeff,Scalar.ratio,cosh_eq,term,P,exp_add]
    ring
  | succ j ih =>
    have he : coeff z j =ᶠ[𝓝 a]
        (fun x => (term z j x + term (-z) j x)/2 - if j = 0 then 1 else 0) :=
      (lt_mem_nhds ha).mono fun _ hx => ih hx
    rw [coeff]
    dsimp only
    rw [he.deriv_eq, deriv_sub_const,deriv_div_const,
      deriv_fun_add (term_diff z j ha) (term_diff (-z) j ha),ih ha,
      ←step z j ha,←step (-z) j ha,ite_eq_right (Nat.succ_ne_zero j)]
    split_ifs with h
    · rw [h]; push_cast; ring
    · ring

private theorem term_limit (z : ℝ) (j : ℕ) :
    Tendsto (term z j) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => exp (-a^2/2+a*z) * (a^2)^j) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*j))
    filter_upwards [eventually_ge_atTop (2*(z+1)),eventually_gt_atTop (0:ℝ)] with a h ha
    rw [pow_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  simpa only [zero_mul,term,Function.comp_def] using! h.mul ((regular z j 0).continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ)))

theorem coeff_limit (z : ℝ) (j : ℕ) :
    Tendsto (coeff z j) atTop (𝓝 (if j = 0 then -1 else 0)) := by
  have h := (((term_limit z j).add (term_limit (-z) j)).div_const 2).sub_const
    (if j = 0 then (1:ℝ) else 0)
  have e : (0+0)/2 - (if j = 0 then (1:ℝ) else 0) = (if j = 0 then -1 else 0) := by
    split <;> norm_num
  rw [e] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ ha => (term_eq z j ha).symm)

private theorem ratio_eq (z : ℝ) (j : ℕ) (hj : 0 < j) {a : ℝ} (ha : 0 < a) :
    coeff z j a / (Scalar.ratio a z * (a^2)^j) =
      (P z j a⁻¹ + exp (-(2*z)*a)*P (-z) j a⁻¹)/(1+exp (-(2*z)*a)) := by
  have he : exp (-(2*z)*a) = exp (-(a*z)) / exp (a*z) := by
    rw [←exp_sub]; congr 1; ring
  rw [term_eq z j ha,ite_eq_right hj.ne',sub_zero,Scalar.ratio,term,term,he,exp_add,exp_add,
    mul_neg,cosh_eq]
  field_simp


/-- Appendix F.1 of `sec:rapid`, leading coefficient at large shifts. -/
theorem normalized {z : ℝ} (hz : 0 < z) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun a : ℝ => coeff z j a / (Scalar.ratio a z * (a^2)^j)) atTop
      (𝓝 (1/(2^j*(j.factorial:ℝ)))) := by
  have h (x : ℝ) := (regular x j 0).continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have he : Tendsto (fun a : ℝ => exp (-(2*z)*a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(2*z)<0))
  have hl := ((h z).add (he.mul (h (-z)))).div (he.const_add 1) (by norm_num)
  simp only [Function.comp_def,zero_mul,add_zero,div_one,P_zero] at hl
  exact hl.congr' ((eventually_gt_atTop 0).mono fun _ ha => (ratio_eq z j hj ha).symm)

end CLRT.Annulus
