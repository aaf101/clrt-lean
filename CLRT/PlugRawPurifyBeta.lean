module

public import CLRT.PlugRawPurifySphere
public import CLRT.LaplaceBeta
public import CLRT.LaplaceChi
public import CLRT.RawSplit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace CLRT.Plug
open ProbabilityTheory Laplace
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}

private theorem gamma_beta_ratio {p b x r t : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    r * (gammaPDFReal p x (r*t) * gammaPDFReal b x (r*(1-t))) =
      gammaPDFReal (p+b) x r * betaPDFReal p b t := by
  have h₁ : 0 ≤ r*t := mul_nonneg hr.le ht.1.le
  have h₂ : 0 ≤ r*(1-t) := mul_nonneg hr.le (sub_nonneg.mpr ht.2.le)
  have hpow : r^(p+b-1) = r^(p-1) * r^(b-1) * r := by
    rw [← Real.rpow_add hr,← Real.rpow_add_one hr.ne',
      show p-1+(b-1)+1 = p+b-1 by ring]
  have he : Real.exp (-(x*r)) =
      Real.exp (-(x*(r*t))) * Real.exp (-(x*(r*(1-t)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hG := Real.Gamma_pos_of_pos (add_pos hp hb)
  rw [gammaPDFReal,ite_eq_left h₁,gammaPDFReal,ite_eq_left h₂,gammaPDFReal,
    ite_eq_left hr.le,betaPDFReal,ite_eq_left (show 0<t ∧ t<1 from ht),Real.mul_rpow hr.le ht.1.le,
    Real.mul_rpow hr.le (sub_nonneg.mpr ht.2.le),Real.rpow_add hx,hpow,he,beta]
  field_simp

private theorem beta_expectation {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ t, f t ∂betaMeasure p b) = ∫ t in Ioo (0:ℝ) 1, betaPDFReal p b t * f t := by
  have hn (t : ℝ) : 0 ≤ betaPDFReal p b t := by
    by_cases h : 0 < t ∧ t < 1
    · exact (betaPDFReal_pos h.1 h.2 hp hb).le
    simp [betaPDFReal,h]
  unfold betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_betaPDFReal p b).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  change ¬(0 < t ∧ t < 1) at ht
  simp [betaPDFReal,ht]

private theorem gamma_fraction_expectation {p b x : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) (f : Test ℝ) :
    (∫ u, ∫ v, f.reject (u/(u+v)) ∂gammaMeasure b x ∂gammaMeasure p x) =
      ∫ t, f.reject t ∂betaMeasure p b := by
  let F (u v : ℝ) := gammaPDFReal p x u * gammaPDFReal b x v * f.reject (u/(u+v))
  have hi : Integrable (Function.uncurry F) := by
    have hm : Measurable (fun p : ℝ × ℝ => f.reject (p.1 / (p.1+p.2))) :=
      f.measurable.comp (by fun_prop)
    refine ((gamma_integrable hp hx).mul_prod (gamma_integrable hb hx)).mul_bdd
      (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [norm_eq_abs,abs_of_nonneg (f.bounds _).1]
    exact (f.bounds _).2
  have hn (u v : ℝ) (h : u < 0 ∨ v < 0) : F u v = 0 := by
    rcases h with h|h <;> simp [F,gammaPDFReal,h.not_ge]
  have hs : (∫ r in Ioi (0:ℝ), gammaPDFReal (p+b) x r) = 1 := by
    rw [← integral_Ici_eq_integral_Ioi,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [gammaPDFReal,show ¬0 ≤ y from hy]),gamma_mass (add_pos hp hb) hx]
  calc
    _ = ∫ u, ∫ v, F u v := by
      rw [gamma_expectation hp hx]
      apply integral_congr_ae
      refine ae_of_all _ fun u => ?_
      dsimp only
      rw [gamma_expectation hb hx,← integral_const_mul]
      simp only [F,mul_assoc]
    _ = _ := by
      rw [quadrant_integral hi hn,beta_expectation hp hb]
      conv => rhs;rw [← one_mul (∫ t in Ioo (0:ℝ) 1, betaPDFReal p b t * f.reject t),
        ← hs,← integral_mul_const]
      rw [hs]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change 0 < r at hr
      have hh : r*t/(r*t+r*(1-t)) = t := by
        rw [show r*t+r*(1-t) = r by ring]
        field_simp
      simp only [F,hh,← mul_assoc]
      rw [mul_assoc r,gamma_beta_ratio hp hb hx hr ht]

def fraction (a : ℝ × ℝ) := a.1/(a.1 + a.2)

theorem fraction_measurable : Measurable fraction := by unfold fraction; fun_prop

theorem gamma_fraction {p b x : ℝ} (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) :
    ((gammaMeasure p x).prod (gammaMeasure b x)).map fraction = betaMeasure p b := by
  let _ := isProbabilityMeasure_gammaMeasure hp hx
  let _ := isProbabilityMeasure_gammaMeasure hb hx
  let _ := isProbabilityMeasureBeta hp hb
  let μ := (gammaMeasure p x).prod (gammaMeasure b x)
  let _ : IsProbabilityMeasure (μ.map fraction) :=
    (Measure.isProbabilityMeasure_map_iff fraction_measurable.aemeasurable).mpr inferInstance
  ext S hS
  let f : Test ℝ := ⟨S.indicator 1,measurable_one.indicator hS,fun t => by
    simp only [Set.indicator,Pi.one_apply]; split <;> simp⟩
  let g : Test (ℝ × ℝ) := ⟨f.reject ∘ fraction,
    f.measurable.comp fraction_measurable,fun _ => f.bounds _⟩
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ.map fraction) _)
    (measure_ne_top _ _) |>.mp
  change Measure.real _ S = Measure.real _ S
  rw [← integral_indicator_one hS,← integral_indicator_one hS (μ := betaMeasure p b)]
  change (∫ t, f.reject t ∂μ.map fraction) = ∫ t, f.reject t ∂betaMeasure p b
  rw [integral_map_of_stronglyMeasurable fraction_measurable f.measurable.stronglyMeasurable]
  change (∫ a, g.reject a ∂(gammaMeasure p x).prod (gammaMeasure b x)) = _
  rw [integral_prod _ (g.integrable μ)]
  exact gamma_fraction_expectation hp hb hx f

end CLRT.Plug

