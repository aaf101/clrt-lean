module

public import CLRT.ABCLagRegular
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact leading gamma factors for both kernels in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra
namespace CLRT.ABC.Lag

private theorem gamma_analytic {ω : ℂ} (hω : 0 < ω.re) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      ∫ t in Ioi (0:ℝ), (t:ℂ)^(ω-1) * Complex.exp (-(z*t))) {z | 0 < z.re} := by
  refine analytic_integral_on (F := fun z (t : ℝ) => (t:ℂ)^(ω-1)*Complex.exp (-(z*t)))
    (isOpen_lt continuous_const Complex.continuous_re) (fun _ => by fun_prop)
    (fun _ => Differentiable.differentiableOn (by fun_prop)) ?_
  intro z hz
  have hz' := half_pos (show 0 < z.re from hz)
  have hi : IntegrableOn (fun t : ℝ => t^(ω.re-1)*Real.exp (-(z.re/2)*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < ω.re-1 by linarith) zero_lt_one hz'
  refine ⟨_,hi,{y : ℂ | z.re/2 < y.re},
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro y hy
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re,
    Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,← neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hy)) (le_of_lt ht)))
    (Real.rpow_nonneg (le_of_lt ht) _)

private theorem gamma_complex {ω r : ℂ} (hω : 0 < ω.re) (hr : 0 < r.re) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(ω-1) * Complex.exp (-(r*t))) =
      (1/r)^ω * Complex.Gamma ω := by
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (1/z)^ω * Complex.Gamma ω) {z | 0 < z.re} := by
    intro z hz
    have hn : z ≠ 0 := fun he => by change 0 < z.re at hz; simp [he] at hz
    have hi : 1/z ∈ Complex.slitPlane := by
      rw [one_div]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
        rw [Complex.inv_re]
        exact div_pos hz (Complex.normSq_pos.mpr hn)))
    exact ((analyticAt_const.div analyticAt_id hn).cpow analyticAt_const hi).mul analyticAt_const
  have hc := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  refine (gamma_analytic hω).eqOn_of_preconnected_of_frequently_eq hg hc
    (show (1:ℂ) ∈ {z | 0 < z.re} by simp) ?_ hr
  have ht : Tendsto Complex.ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (x := (1:ℝ))).tendsto_nhdsWithin
        (show MapsTo Complex.ofReal ({1}ᶜ : Set ℝ) ({1}ᶜ : Set ℂ) by intro y; simp)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht'
  exact Complex.integral_cpow_mul_exp_neg_mul_Ioi hω ht'

/-- Evaluation of the leading integral for complex parameters in the
right half-plane, with the principal branch of the power. -/
theorem leading_complex {ω r : ℂ} (hω : 0 < ω.re) (hr : 0 < r.re) (b : ℂ) :
    leading ω b r = b * ((1/r)^ω * Complex.Gamma ω) := by
  rw [leading,← gamma_complex hω hr,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring

end CLRT.ABC.Lag
