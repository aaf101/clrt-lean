module

public import CLRT.CriticalRadialLag
public import CLRT.LaplaceChi

/-! Gaussian integrability of the remaining radial factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

open ProbabilityTheory Conditional

private theorem critical_tail {a : ℝ} (ha : 0 < a) (hp : a < p) :
    IntegrableOn (fun y : ℝ => y^(a-1)/(1+y)^p) (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => y^(a-1)/(1+y)^p) := by fun_prop
  have hp₀ := ha.trans hp
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < a-1 by linarith)).1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy₀ := hy.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (Real.one_le_rpow (by linarith) hp₀.le)
  · refine ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr
      (show a-1-p < -1 by linarith)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy₀ := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (by positivity),Real.rpow_sub hy₀ (a-1) p]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow hy₀.le (by linarith) hp₀.le)

private theorem critical_gamma {a : ℝ} (ha : 0 < a) (hp : a < p) :
    Integrable (fun y : ℝ => Real.exp (y/2)/(1+y)^p) (gammaMeasure a (1/2)) := by
  rw [gammaMeasure,integrable_withDensity_iff
    (show Measurable (gammaPDF a (1/2)) from (measurable_gammaPDFReal _ _).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi := ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (critical_tail ha hp)).const_mul (((1:ℝ)/2)^a / Real.Gamma a)
  refine (IntegrableOn.integrable_indicator hi measurableSet_Ici).congr ?_
  refine ae_of_all _ fun y => ?_
  simp only [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha (show (0:ℝ) < 1/2 by norm_num) _)]
  by_cases hy : 0 ≤ y
  · rw [indicator_of_mem (show y ∈ Ici (0:ℝ) from hy)]
    simp only [gammaPDFReal,ite_eq_left hy]
    have he : Real.exp (y/2)*Real.exp (-(1/2*y)) = 1 := by
      rw [← Real.exp_add,show y/2 + -(1/2*y) = 0 by ring, Real.exp_zero]
    conv_lhs => rw [← mul_one (_*_ : ℝ)]; rhs; rw [← he]
    ring
  · simp [hy,indicator,gammaPDFReal]

theorem critical_radial_int (n : ℕ) (hp : ((n:ℝ)+1)/2 < p) :
    Integrable (fun T : Fin (n+1) → ℝ => Real.exp (colSq T/2)/(1+colSq T)^p)
      (gaussian 0) := by
  have h := critical_gamma (by positivity) hp
  rw [← Laplace.chi_gamma] at h
  have hm : Measurable (fun y : ℝ => Real.exp (y/2)/(1+y)^p) := by fun_prop
  have hc : Measurable (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  exact (integrable_map_measure hm.aestronglyMeasurable hc.aemeasurable).mp h

private theorem cube_int (k : ℕ) :
    Integrable (fun S : Fin k → ℝ => (1+colSq S)^3) (gaussian 0) := by
  have h := Upper.central_integrable k (by norm_num : (1/2:ℝ) < 1)
  refine (h.const_mul (384*Real.exp (1/4))).mono' (Continuous.aestronglyMeasurable (by unfold colSq; fun_prop)) ?_
  refine ae_of_all _ fun S => ?_
  have h₀ : 0 ≤ colSq S := by unfold colSq; positivity
  rw [Real.norm_of_nonneg (by positivity),mul_assoc,← Real.exp_add]
  have hp := Real.pow_div_factorial_le_exp (1/4 + 1/2*colSq S/2) (by positivity) 3
  norm_num [Nat.factorial] at hp
  linarith

theorem critical_product_int (n : ℕ) (hp : (((n+1:ℕ):ℝ)+1)/2 < p) :
    Integrable (fun y : Columns (n+2) =>
      (1+colSq y.1)^3 * (Real.exp (colSq y.2/2)/(1+colSq y.2)^p)) (columnsLaw 0 0) :=
  (cube_int _).mul_prod (critical_radial_int (n+1) hp)

end CLRT.ABC

