module

public import CLRT.Decision
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace CLRT
variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- `sec:infinity`. The inner expectation is over observations. -/
def wap (W : Measure Θ) (P : Θ → Measure Ω) (φ : Test Ω) : ℝ :=
  ∫ θ, power P φ θ ∂W

variable (W : Measure Θ) [IsProbabilityMeasure W] (P : Θ → Measure Ω)
  [∀ θ, IsProbabilityMeasure (P θ)] (ψ φ : Test Ω) (a b : Θ → ℝ)

private theorem intPower (τ : Test Ω) (h : AEStronglyMeasurable (power P τ) W) :
    Integrable (power P τ) W := by
  refine (integrable_const (1 : ℝ)).mono' h (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (power_mem P τ θ).1]
  exact (power_mem P τ θ).2

/-- `cor:infinity`. For any mixing distribution, given the pointwise size
and power comparisons of the fixed rule in `thm:main`, the precise criterion
for a strict WAP gain is positive weight on identified alternatives. -/
theorem wap_comparison
    (hψ : AEStronglyMeasurable (power P ψ) W)
    (hφ : AEStronglyMeasurable (power P φ) W)
    (tie : ∀ θ, a θ = 0 → power P ψ θ = power P φ θ)
    (strict : ∀ θ, a θ ≠ 0 → power P φ θ < power P ψ θ) :
    wap W P φ ≤ wap W P ψ ∧ (wap W P φ < wap W P ψ ↔ 0 < W {θ | a θ ≠ 0}) := by
  let g := fun θ => power P ψ θ - power P φ θ
  have hg : Integrable g W := (intPower W P ψ hψ).sub (intPower W P φ hφ)
  have hgn : 0 ≤ g := by
    intro θ
    by_cases ha : a θ = 0
    · exact sub_nonneg.mpr (tie θ ha).ge
    · exact sub_nonneg.mpr (strict θ ha).le
  have hs : Function.support g = {θ | a θ ≠ 0} := by
    ext θ
    change power P ψ θ - power P φ θ ≠ 0 ↔ a θ ≠ 0
    exact ⟨fun hn he => hn (sub_eq_zero.mpr (tie θ he)),
      fun hn => (sub_pos.mpr (strict θ hn)).ne'⟩
  have he : wap W P ψ - wap W P φ = ∫ θ, g θ ∂W :=
    (integral_sub (intPower W P ψ hψ) (intPower W P φ hφ)).symm
  rw [← sub_nonneg, ← sub_pos, he, integral_pos_iff_support_of_nonneg hgn hg, hs]
  exact ⟨integral_nonneg hgn, Iff.rfl⟩

/-- `cor:infinity`. Quantitative bound on a fixed sphere. The moment is
automatically finite even when the radius restriction holds only W-a.s. -/
theorem wap_on_sphere {R δ : ℝ} (hδ : 0 < δ)
    (hψ : AEStronglyMeasurable (power P ψ) W)
    (hφ : AEStronglyMeasurable (power P φ) W)
    (ha : Measurable a)
    (hs : ∀ᵐ θ ∂W, a θ ^ 2 + b θ ^ 2 = R ^ 2)
    (hw : 0 < W {θ | a θ ≠ 0})
    (tie : ∀ θ, a θ = 0 → power P ψ θ = power P φ θ)
    (gain : ∀ θ, a θ ≠ 0 → gainFloor δ (a θ) (b θ) ≤ power P ψ θ - power P φ θ) :
    0 < δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, a θ ^ 2 ∂W) ∧
    δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, a θ ^ 2 ∂W) ≤ wap W P ψ - wap W P φ := by
  have hi : Integrable (fun θ => a θ ^ 2) W := by
    refine (integrable_const (R ^ 2)).mono' (ha.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hs] with θ h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg (b θ))) h.le
  have hsupp : Function.support (fun θ => a θ ^ 2) = {θ | a θ ≠ 0} := by
    ext θ
    simp [Function.support]
  constructor
  · apply mul_pos (mul_pos hδ (Real.exp_pos _))
    rw [integral_pos_iff_support_of_nonneg (fun θ => sq_nonneg (a θ)) hi, hsupp]
    exact hw
  · unfold wap
    rw [← integral_const_mul, ← integral_sub (intPower W P ψ hψ) (intPower W P φ hφ)]
    apply integral_mono_ae (hi.const_mul _) ((intPower W P ψ hψ).sub (intPower W P φ hφ))
    filter_upwards [hs] with θ h
    by_cases hz : a θ = 0
    · simp [hz, tie θ hz]
    · apply le_trans _ (gain θ hz)
      unfold gainFloor
      rw [h]
      exact le_of_eq (by ring)

/-- `cor:infinity`. For two nonrandomized rules of equal central size,
half the central disagreement consists of rejections removed from φ. -/
theorem disagreement_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hψ : ψ.Binary) (hφ : φ.Binary)
    (hs : (∫ ω, ψ.reject ω ∂μ) = ∫ ω, φ.reject ω ∂μ) :
    (∫ ω, φ.reject ω * (1 - ψ.reject ω) ∂μ) =
      μ.real {ω | ψ.reject ω ≠ φ.reject ω} / 2 := by
  let D := {ω | ψ.reject ω ≠ φ.reject ω}
  have hd : MeasurableSet D := (measurableSet_eq_fun ψ.measurable φ.measurable).compl
  have hi : Integrable (D.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hd
  have he : (fun ω => φ.reject ω * (1 - ψ.reject ω)) =
      fun ω => (D.indicator (1 : Ω → ℝ) ω + (φ.reject ω - ψ.reject ω)) / 2 := by
    funext ω
    rcases hφ ω with h|h <;> rcases hψ ω with k|k <;>
      norm_num [D, Set.indicator, h, k]
  have hi' : Integrable (fun ω => φ.reject ω - ψ.reject ω) μ :=
    (φ.integrable μ).sub (ψ.integrable μ)
  rw [he, integral_div, integral_add hi hi',
    integral_indicator_one hd, integral_sub (φ.integrable μ) (ψ.integrable μ), hs,
    sub_self, add_zero]

/-- `cor:infinity`. A strict gain under any law absolutely continuous with
respect to the central law implies distinctness as defined in the paper. -/
theorem distinct_of_strict_gain (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    (hac : ν ≪ μ) (hψ : ψ.Binary) (hφ : φ.Binary)
    (hs : (∫ ω, ψ.reject ω ∂μ) = ∫ ω, φ.reject ω ∂μ)
    (hg : (∫ ω, φ.reject ω ∂ν) < ∫ ω, ψ.reject ω ∂ν) :
    0 < ∫ ω, φ.reject ω * (1 - ψ.reject ω) ∂μ := by
  rw [disagreement_mass ψ φ μ hψ hφ hs]
  refine div_pos (ENNReal.toReal_pos ?_ (measure_ne_top _ _)) (by norm_num)
  intro h
  have he : ψ.reject =ᵐ[μ] φ.reject := ae_iff.mpr h
  exact hg.ne' (integral_congr_ae (hac.ae_eq he))

omit [∀ θ, IsProbabilityMeasure (P θ)] in
/-- `cor:infinity`. Even a weak WAP improvement at each radius precludes
eventual strict superiority of the CLRT. -/
theorem no_eventual_order (weights : ℝ → Measure Θ)
    (h : ∀ R, 0 < R → wap (weights R) P φ ≤ wap (weights R) P ψ) :
    ¬ ∃ R₀ : ℝ, ∀ R ≥ R₀, wap (weights R) P ψ < wap (weights R) P φ := by
  rintro ⟨R₀, hR⟩
  exact (h (max R₀ 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).not_gt
    (hR _ (le_max_left _ _))

end CLRT
