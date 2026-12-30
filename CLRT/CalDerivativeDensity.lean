module

public import CLRT.LaplaceChi
public import CLRT.PositiveBranch
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The marginal density and its scaled derivative in `sec:calproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CalDerivative
open Real

open Calibration ProbabilityTheory

variable {n m : ℕ} {c X x y α q : ℝ}


/-- Chi-square density with n+1 degrees of freedom. -/
def density (n : ℕ) := gammaPDFReal (((n:ℝ)+1)/2) (1/2)

theorem density_pos (n : ℕ) (hx : 0 < x) : 0 < density n x :=
  gammaPDFReal_pos (by positivity) (by norm_num) hx

theorem density_meas (n : ℕ) : Measurable (density n) := measurable_gammaPDFReal _ _

private theorem density_cont (n : ℕ) (hx : 0 < x) : ContinuousAt (density n) x := by
  let a := ((n:ℝ)+1)/2
  have hh : ContinuousAt (fun y : ℝ => (1/2 : ℝ)^a / Gamma a * y^(a-1) *
      exp (-(1/2*y))) x := by
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))).mul (by fun_prop)
  apply hh.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [density,gammaPDFReal,a,ite_eq_left (le_of_lt (show 0 < y from hy))]

private theorem density_Ioc (n : ℕ) (x y : ℝ) :
    (chiSqLaw (n+1)).real (Ioc x y) = ∫ t in Ioc x y, density n t := by
  have ha : 0 < ((n:ℝ)+1)/2 := by positivity
  rw [←integral_indicator_one measurableSet_Ioc,Laplace.chi_gamma,gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF (((n:ℝ)+1)/2) (1/2)) from
        (density_meas n).ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha (by norm_num : (0:ℝ)<1/2) _),
    smul_eq_mul,indicator,density,Pi.one_apply]
  split <;> simp

private theorem density_diff (n : ℕ) (x y : ℝ) :
    (chiSqLaw (n+1)).real (Iic y) - (chiSqLaw (n+1)).real (Iic x) =
      ∫ t in x..y, density n t := by
  rcases le_total x y with h|h
  · rw [← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,
      Iic_sdiff_Iic,intervalIntegral.integral_of_le h,density_Ioc]
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,←density_Ioc,
    ← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,neg_sub]

theorem cdf_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (fun y => (chiSqLaw (n+1)).real (Iic y)) (density n x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f:=density n) (a:=x))
    (density_meas n).stronglyMeasurable.stronglyMeasurableAtFilter (density_cont n hx)
  apply (hd.const_add ((chiSqLaw (n+1)).real (Iic x))).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by dsimp only; rw [← density_diff]; ring


def slope (n : ℕ) (x z : ℝ) := density n (x*z) * z

theorem slope_zero (n : ℕ) (hx : 0 < x) {z : ℝ} (hz : z ≤ 0) :
    slope n x z = 0 := by
  rcases hz.eq_or_lt with h|h
  · simp [slope,h]
  simp [slope,density,gammaPDFReal,not_le_of_gt (mul_neg_of_pos_of_neg hx h)]

theorem slope_nonneg (n : ℕ) (hx : 0 < x) (z : ℝ) : 0 ≤ slope n x z := by
  rcases le_or_gt z 0 with h|h
  · rw [slope_zero n hx h]
  exact (mul_pos (density_pos n (mul_pos hx h)) h).le

private theorem slope_formula (n : ℕ) (hx : 0 < x) {z : ℝ} (hz : 0 < z) :
    let a := ((n:ℝ)+1)/2
    slope n x z = (1/2:ℝ)^a / Gamma a * (x*z)^a * exp (-(1/2*(x*z))) / x := by
  intro a
  rw [slope,density,gammaPDFReal,ite_eq_left (mul_pos hx hz).le,
    Real.rpow_sub_one (mul_pos hx hz).ne']
  unfold a
  field_simp

theorem slope_bound (n : ℕ) (hc : 0 < c) :
    ∃ B : ℝ, ∀ x ∈ Ioo (c/2) (2*c), ∀ z ≤ 1, ‖slope n x z‖ ≤ B := by
  let a := ((n:ℝ)+1)/2
  have ha : 0 < a := by unfold a; positivity
  let C := (1/2:ℝ)^a / Gamma a
  have hC : 0 < C := div_pos (by positivity) (Gamma_pos_of_pos ha)
  refine ⟨C * (2*c)^a / (c/2),?_⟩
  rintro x ⟨h₁,h₂⟩ z hz
  have hx : 0 < x := lt_trans (by positivity) h₁
  rw [Real.norm_of_nonneg (slope_nonneg n hx z)]
  rcases le_or_gt z 0 with h|h
  · rw [slope_zero n hx h]; positivity
  rw [slope_formula n hx h]
  change C * (x*z)^a * exp _ / x ≤ _
  apply div_le_div₀ (by positivity) _ (by positivity) h₁.le
  have he : exp (-(1/2*(x*z))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact rpow_le_rpow (mul_pos hx h).le ((mul_le_of_le_one_right hx.le hz).trans h₂.le) ha.le

theorem slope_deriv (n : ℕ) (hx : 0 < x) (z : ℝ) :
    HasDerivAt (fun t => (chiSqLaw (n+1)).real (Iic (t*z))) (slope n x z) x := by
  rcases le_or_gt z 0 with h|h
  · rw [slope_zero n hx h]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact residual_zero n (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) h)
  simpa only [one_mul,slope,Function.comp_def] using
    (cdf_deriv n (mul_pos hx h)).comp x ((hasDerivAt_id' x).mul_const z)

end CLRT.CalDerivative
