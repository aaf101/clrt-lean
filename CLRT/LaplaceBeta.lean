module

public import CLRT.LaplaceBetaMoment
public import CLRT.LaplaceBetaQuadrant
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The beta–gamma integral in the Laplace calibration

For independent gamma variables with a common rate the first variable
is the product of their sum and a beta fraction. The identity applies
to arbitrary bounded measurable signed functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
namespace CLRT.Laplace

variable {p b x B : ℝ} {f : ℝ → ℝ}

theorem gamma_expectation (hp : 0 < p) (hx : 0 < x) (f : ℝ → ℝ) :
    (∫ u, f u ∂gammaMeasure p x) = ∫ u, gammaPDFReal p x u * f u := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal p x).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (gammaPDFReal_nonneg hp hx _)]

theorem gamma_mass (hp : 0 < p) (hx : 0 < x) : (∫ u, gammaPDFReal p x u) = 1 := by
  have := isProbabilityMeasure_gammaMeasure hp hx
  simpa using (gamma_expectation hp hx (fun _ => 1)).symm

theorem gamma_integrable (hp : 0 < p) (hx : 0 < x) : Integrable (gammaPDFReal p x) :=
  Integrable.of_integral_ne_zero (by rw [gamma_mass hp hx]; exact one_ne_zero)

private theorem gamma_section {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1)
    (p b : ℝ) (hx : 0 < x) (f : ℝ → ℝ) :
    r * (gammaPDFReal p x (r*t) * f (r*t) * gammaPDFReal b x (r*(1-t))) =
      x^(p+b) * (Real.exp (-x*r) * (r^(p+b-1) / (Real.Gamma p * Real.Gamma b) *
        (t^(p-1) * (1-t)^(b-1) * f (r*t)))) := by
  have hp : 0 ≤ r*t := mul_nonneg hr.le ht.1.le
  have hb : 0 ≤ r*(1-t) := mul_nonneg hr.le (sub_nonneg.mpr ht.2.le)
  have hpow : r^(p+b-1) = r^(p-1) * r^(b-1) * r := by
    rw [← Real.rpow_add hr,← Real.rpow_add_one hr.ne',
      show p-1+(b-1)+1 = p+b-1 by ring]
  have he : Real.exp (-x*r) =
      Real.exp (-(x*(r*t))) * Real.exp (-(x*(r*(1-t)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gammaPDFReal,ite_eq_left hp,gammaPDFReal,ite_eq_left hb,Real.mul_rpow hr.le ht.1.le,
    Real.mul_rpow hr.le (sub_nonneg.mpr ht.2.le),Real.rpow_add hx,hpow,he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- `lem:cal`. Beta–gamma change of variables for a bounded signed
function. The variable r is the total of the two independent gamma
variables and t their first fraction. -/
theorem gamma_beta (hp : 0 < p) (hb : 0 < b) (hx : 0 < x)
    (hf : Measurable f) (hB : ∀ u, |f u| ≤ B) :
    (∫ u, f u ∂gammaMeasure p x) =
      x^(p+b) * ∫ r in Ioi (0:ℝ), Real.exp (-x*r) *
        (r^(p+b-1) / (Real.Gamma p * Real.Gamma b) *
          ∫ t in Ioo (0:ℝ) 1, t^(p-1) * (1-t)^(b-1) * f (r*t)) := by
  let F (u v : ℝ) := gammaPDFReal p x u * f u * gammaPDFReal b x v
  have hi : Integrable (Function.uncurry F) :=
    ((gamma_integrable hp hx).mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hB u)).mul_prod
      (gamma_integrable hb hx)
  have hn (u v : ℝ) (h : u < 0 ∨ v < 0) : F u v = 0 := by
    rcases h with h|h <;> simp [F,gammaPDFReal,h.not_ge]
  have h₀ (u : ℝ) : (∫ v, F u v) = gammaPDFReal p x u * f u := by
    unfold F
    rw [integral_const_mul,gamma_mass hb hx,mul_one]
  have h := quadrant_integral hi hn
  simp_rw [h₀] at h
  rw [gamma_expectation hp hx,h,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  simp_rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun t ht => gamma_section hr ht p b hx f

end CLRT.Laplace
