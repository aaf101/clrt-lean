module

public import CLRT.OracleSupportScale
public import CLRT.OracleAngularLimitDefs
public import CLRT.OracleDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian derivative and event bounds in `sec:dirproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Oracle
open Real

open ProbabilityTheory Inversion FirstOrder

variable {k n : ℕ} {α a b q : ℝ}


/-- Angle estimates on the full good event of Appendix A.3. -/
theorem angle_half (b : ℝ) (hb : b ≠ 0) (u t : Fin k → ℝ) (hu : colSq u = 1)
    (ht : colSq t ≤ b^2/4) :
    let T := b • u + t
    let ρ := cosLine u T
    b^2/4 ≤ colSq T ∧ 1/3 ≤ ρ ∧ ρ ≤ 1 ∧ 1 - ρ ≤ 1 - ρ^2 ∧
      1 - ρ^2 = perp u t / colSq T ∧ 1 - ρ^2 ≤ 4*colSq t/b^2 := by
  intro T ρ
  obtain ⟨hb₂,hq⟩ := length_good b hb u t hu ht
  have hq₁ : b^2/4 ≤ colSq T := by unfold T; linarith only [hq]
  have hp : 0 < colSq T := by linarith only [hb₂,hq₁]
  obtain ⟨hz,hz'⟩ := perp_mem u t hu
  have hd : colDot u T = b + colDot u t := by
    calc
      colDot u T = b * colSq u + colDot u t := by
        simp only [T,colDot,colSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hu,mul_one]
  have hd₂ : b^2/4 ≤ (colDot u T)^2 := by
    rw [hd]
    unfold perp at hz
    linarith only [ht,hz,sq_nonneg (b+2*colDot u t)]
  have hperp : colSq T - colDot u T ^ 2 = perp u t := perp_shift u t b hu
  have hρ : ρ^2 = (colDot u T)^2 / colSq T := by
    unfold ρ cosLine
    rw [div_pow,sq_abs,Real.sq_sqrt hp.le]
  have hl : (1/3:ℝ)^2 ≤ ρ^2 := by
    rw [hρ,le_div_iff₀ hp]
    linarith only [hd₂,ht,hperp,hz',hp]
  have hv : ρ^2 ≤ 1 := by
    rw [hρ,div_le_iff₀ hp]
    linarith only [hz,hperp]
  have hr : 0 ≤ ρ := by unfold ρ cosLine; positivity
  have h₁ : ρ ≤ 1 := (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp hv)
  have he : 1 - ρ^2 = perp u t / colSq T := by
    rw [eq_div_iff hp.ne',mul_comm]
    exact cosLine_identity u t b hu hp
  refine ⟨hq₁,(sq_le_sq₀ (by norm_num) hr).mp hl,h₁,?_,he,?_⟩
  · gcongr
    simpa [pow_two] using mul_le_mul_of_nonneg_left h₁ hr
  rw [he,div_le_div_iff₀ hp hb₂]
  have hu₁ := mul_le_mul_of_nonneg_right hz' hb₂.le
  have hu₂ := mul_le_mul_of_nonneg_right hq₁ (hz.trans hz')
  linarith only [hu₁,hu₂]


private def normalMass (x : ℝ) := ∫ t in (0:ℝ)..x, gaussianPDFReal 0 1 t

private theorem normalMass_deriv (x : ℝ) :
    HasDerivAt normalMass (gaussianPDFReal 0 1 x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
    (measurable_gaussianPDFReal _ _).stronglyMeasurable.stronglyMeasurableAtFilter
  unfold gaussianPDFReal
  fun_prop

private theorem normalMass_sub {z : ℝ} (hz : 0 ≤ z) (v : ℝ) :
    miss z v = normalMass (z-v) - normalMass (-z-v) := by
  rw [normalMass,normalMass,intervalIntegral.integral_interval_sub_left
    (integrable_gaussianPDFReal _ _).intervalIntegrable
    (integrable_gaussianPDFReal _ _).intervalIntegrable,
    ← intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (neg_le_self hz), miss, integral_Icc_eq_integral_Ioc]
  simp only [gaussianPDFReal_sub,zero_add]

theorem miss_partials {z : ℝ} (hz : 0 < z) (v : ℝ) :
    HasDerivAt (fun w => miss w v)
      (gaussianPDFReal 0 1 (z-v) + gaussianPDFReal 0 1 (-z-v)) z ∧
    HasDerivAt (miss z) (gaussianPDFReal 0 1 (-z-v) - gaussianPDFReal 0 1 (z-v)) v := by
  constructor
  · have h := ((normalMass_deriv (z-v)).comp z ((hasDerivAt_id' z).sub_const v)).sub
      ((normalMass_deriv (-z-v)).comp z ((hasDerivAt_id' z).neg.sub_const v))
    simp only [mul_one,mul_neg,sub_neg_eq_add] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with w hw
    exact normalMass_sub (le_of_lt hw) v
  have h := ((normalMass_deriv (z-v)).comp v ((hasDerivAt_id' v).const_sub z)).sub
    ((normalMass_deriv (-z-v)).comp v ((hasDerivAt_id' v).const_sub (-z)))
  simp only [mul_neg,mul_one,neg_sub_neg] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (normalMass_sub hz.le))


/-- Gaussian envelope for the partial derivatives along the comparison rectangle. -/
theorem miss_partial_bounds (Z : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A z v : ℝ, 0 ≤ A → z ∈ Ioc 0 Z → v ∈ Icc (A/3) A →
      |deriv (fun w => miss w v) z| ≤ C * exp (-(A^2)/36) ∧
      |deriv (miss z) v| ≤ C * exp (-(A^2)/36) := by
  let B := (√(2 * π))⁻¹ * exp (Z^2 / 2)
  refine ⟨2*B,by unfold B; positivity,?_⟩
  intro A z v hA hz hv
  have hpdf (x : ℝ) (hx : x ≤ Z-A/3) :
      |gaussianPDFReal 0 1 x| ≤ B * exp (-(A^2)/36) := by
    have ht : A^2 ≤ (3*(Z-x))^2 := pow_le_pow_left₀ hA (by linarith) _
    have he : -(x^2)/2 ≤ Z^2/2 + -(A^2)/36 := by linarith only [ht,sq_nonneg (Z+x)]
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,B,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
  obtain ⟨h₁,h₂⟩ := miss_partials hz.1 v
  rw [h₁.deriv,h₂.deriv,mul_assoc,two_mul]
  have hp := hpdf (z-v) (by linarith [hz.2,hv.1])
  have hm := hpdf (-z-v) (by linarith [hz.1,hz.2,hv.1])
  exact ⟨(abs_add_le _ _).trans (add_le_add hp hm),(abs_sub _ _).trans (add_le_add hm hp)⟩

end CLRT.Oracle
