module

public import CLRT.PlugSizeDefs
public import CLRT.PoleCalibrationMoments
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strict supporting line for a chi-square upper tail in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

open ProbabilityTheory

theorem integral_strict {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x < g x) : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  rw [← sub_pos,← integral_sub hg hf]
  have hn : 0 ≤ᵐ[μ] fun x => g x-f x := h.mono fun _ hx => sub_nonneg.mpr hx.le
  refine (integral_nonneg_of_ae hn).lt_of_ne ?_
  intro he
  obtain ⟨x,hx,hx'⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hn
    (hg.sub hf)).mp he.symm)).exists
  exact (sub_pos.mpr hx).ne' hx'

theorem chi_pos (n : ℕ) : ∀ᵐ x ∂chiSqLaw (n+1), 0 < x := by
  have h : ∀ᵐ x ∂chiSqLaw (n+1), x ≠ 0 := by
    rw [ae_iff]
    simp
  exact ((chiSqLaw_nonneg _).and h).mono (fun _ hx => hx.1.lt_of_ne (Ne.symm hx.2))

private theorem density_order {x y : ℝ} (h : |x| ≤ |y|) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith only [pow_le_pow_left₀ (abs_nonneg x) h 2,sq_abs x,sq_abs y]

private theorem normal_tangent (hc : 0 ≤ c) (hx : 0 ≤ x) :
    miss x 0 ≤ miss c 0 + 2*gaussianPDFReal 0 1 c*(x-c) := by
  let g := fun u => gaussianPDFReal 0 1 u - gaussianPDFReal 0 1 c
  let F := fun r => (Icc (-r) r).indicator g
  have hi (r : ℝ) : Integrable (F r) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (integrable_gaussianPDFReal 0 1).integrableOn.sub (integrableOn_const (by finiteness))
  have he (r : ℝ) (hr : 0 ≤ r) :
      (∫ u, F r u) = miss r 0 - (r - -r)*gaussianPDFReal 0 1 c := by
    rw [show F r = _ from rfl,integral_indicator measurableSet_Icc]
    unfold g
    rw [integral_sub (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const (by finiteness)),setIntegral_const,smul_eq_mul,volume_real_Icc,
      max_eq_left (by linarith)]
    rfl
  have h : F x ≤ F c := by
    intro u
    by_cases h₁ : u ∈ Icc (-c) c
    · rw [show F c u = g u from indicator_of_mem h₁ _]
      by_cases h₂ : u ∈ Icc (-x) x
      · exact (indicator_of_mem h₂ g).le
      rw [show F x u = 0 from indicator_of_notMem h₂ _]
      exact sub_nonneg.mpr (density_order (by rw [abs_of_nonneg hc];exact abs_le.mpr h₁))
    rw [show F c u = 0 from indicator_of_notMem h₁ _]
    by_cases h₂ : u ∈ Icc (-x) x
    · rw [show F x u = g u from indicator_of_mem h₂ _]
      exact sub_nonpos.mpr (density_order (by
        rw [abs_of_nonneg hc]; exact le_of_not_ge (fun h => h₁ (abs_le.mp h))))
    exact (indicator_of_notMem h₂ g).le
  have h' := integral_mono (hi x) (hi c) h
  rw [he _ hx,he _ hc] at h'
  linarith

theorem chi_one_cdf (hx : 0 ≤ x) :
    (chiSqLaw 1).real (Iic x) = miss (√x) 0 := by
  rw [miss_eq_prob,chiSqLaw_one,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  have he : (fun x : ℝ => x^2) ⁻¹' Iic x = Icc (-(√x)) (√x) := by
    ext y
    change y^2 ≤ x ↔ -√x ≤ y ∧ y ≤ √x
    rw [← abs_le,le_sqrt (abs_nonneg _) hx,sq_abs]
  rw [he]
  rfl

/-- Applying the supporting line at denominator one is strict as soon
as the residual variance differs from its mean. -/
theorem tail_tangent (hγ : γ ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≠ 1) :
    γ - zStar hγ*gaussianPDFReal 0 1 (zStar hγ)*(t-1) <
      (chiSqLaw 1).real (Ioi (zStar hγ^2*t)) := by
  have hz := (zStar_spec hγ).1
  have h₁ := zStar_cdf hγ
  rw [chi_one_cdf (sq_nonneg _),sqrt_sq hz.le] at h₁
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,chi_one_cdf (by positivity),
    sqrt_mul (sq_nonneg _),sqrt_sq hz.le]
  have hs : √t ≠ 1 := fun he => ht' (by rw [← sq_sqrt ht,he,one_pow])
  have he : 2*(√t-1) < t-1 := by
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hs),sq_sqrt ht]
  have h₂ := normal_tangent hz.le (show 0 ≤ zStar hγ*√t by positivity)
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left he
    (mul_pos hz (gaussianPDFReal_pos 0 1 (zStar hγ) one_ne_zero))]

end CLRT.PlugSize
