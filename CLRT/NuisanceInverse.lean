module
public import CLRT.NuisanceWeak
public import CLRT.AxisAngular
import all CLRT.NuisanceSequence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weak limit and the inverse third moment of b/A in eq:inverse. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CLRT.Nuisance
open Scale

variable {k : ℕ} {τ A C : ℝ} (i : Fin k) (μ : FinitePrior Alt)

private theorem inverse_identity (hτ : 0 < τ) {v : ℝ} (hv : v ≤ 1) :
    (τ^3)⁻¹ * ((ENNReal.ofReal (Y τ v) ^ 3)⁻¹).toReal = (1-v)^(-3/2:ℝ) := by
  have hp : 0 ≤ Y τ v := by unfold Y; positivity
  have hy := sub_nonneg.mpr hv
  rw [ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp,Y,mul_pow,inv_pow,
    Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hy,show (-3/2:ℝ) = -((1/2:ℝ) * (↑(3:ℕ):ℝ)) by
      norm_num,Real.rpow_neg hy, mul_inv, inv_inv]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- The inverse third moment is written in extended nonnegative reals
to allow the limiting distribution to assign positive mass to zero. -/
theorem inverse_moment (hτ : 0 < τ) (ν : ProbabilityMeasure ℝ)
    (hs : ∀ᵐ v ∂(ν : Measure ℝ), v ∈ Icc (0:ℝ) 1)
    (hC : 1 < C)
    (hz : ∀ s, (∫ v, Real.exp (C^2*v/2) * angularIntegrand C s v
      ∂(ν : Measure ℝ)) = 0) :
    (∫⁻ y, (ENNReal.ofReal y ^ 3)⁻¹ ∂(ν.map (Y τ) : Measure ℝ)) = ∞ := by
  obtain ⟨η,he,ha,hd⟩ := make_tilt C _ hs hz
  have hm : (η : Measure ℝ) ≤ ENNReal.ofReal (Real.exp (C^2/2)) • (ν:Measure ℝ) := by
    apply Measure.le_iff.mpr
    intro S hS
    have h := ENNReal.ofReal_le_ofReal (hd S hS)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ofReal_measureReal,ofReal_measureReal] at h
    exact h
  by_contra hf
  let g : ℝ → ℝ≥0∞ := fun y => (ENNReal.ofReal y ^ 3)⁻¹
  have hg : Measurable g := by unfold g; fun_prop
  change (∫⁻ y, g y ∂(ν.map (Y τ) : Measure ℝ)) ≠ ∞ at hf
  rw [ProbabilityMeasure.toMeasure_map,lintegral_map hg (continuous_Y τ).measurable] at hf
  have hi : (∫⁻ v, g (Y τ v) ∂(η:Measure ℝ)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono' hm le_rfl)
    rw [lintegral_smul_measure,smul_eq_mul]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
  have hG : Measurable (fun v => g (Y τ v)) := hg.comp (continuous_Y τ).measurable
  apply angular_transform_forces_inverse_moment (η:Measure ℝ) hC he ha
  constructor
  · filter_upwards [ae_lt_top hG hi] with v hv h
    simp [h,g,Y] at hv
  apply ((integrable_toReal_of_lintegral_ne_top hG.aemeasurable hi).const_mul ((τ^3)⁻¹)).congr
  exact he.mono fun _ hv => inverse_identity hτ hv.2

/-- Both assertions of eq:inverse on the same subsequence of the
actual X-indexed angular comparison in Appendix D.1. -/
theorem inverse (n : ℕ) {α c₀ τ : ℝ} {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hc₀ : 0 < c₀)
    (he : (chiSqLaw 1).real (Iic c₀) = 1-α)
    (hτ : 0 < τ) (ht : τ < min (1/2) (c₀/2))
    (hA : Tendsto A atTop atTop) (hp : ∀ j, 0 < A j)
    (hN : ∀ᶠ j in atTop, Z τ (μ j) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ ((n+2)+4) ≤
      N (0 : Fin (n+2)) (A j) (μ j))
    (hz : AxisAngularSmall n α τ μ A) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (fun j => angularLaw (0:Fin (n+2)) (μ (p j)) (hp (p j))) atTop (𝓝 ν) ∧
      (∀ᵐ v ∂(ν:Measure ℝ), v ∈ Icc (0:ℝ) 1) ∧
      Tendsto (fun j => scaledLaw (0:Fin (n+2)) (μ (p j)) (hp (p j))) atTop (𝓝 (ν.map (Y τ))) ∧
      (∫⁻ y, (ENNReal.ofReal y ^ 3)⁻¹ ∂(ν.map (Y τ) : Measure ℝ)) = ∞ := by
  let i := (0 : Fin (n+2))
  let C := Real.sqrt (c₀/τ)
  have hs : τ*C^2 = c₀ := by
    rw [show C^2 = c₀/τ from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hτ.ne']
  have hC : 1 < C := by
    have h : 1 < c₀/τ := (one_lt_div hτ).mpr (by linarith [(lt_min_iff.mp ht).2])
    exact (Real.lt_sqrt zero_le_one).mpr (by simpa using h)
  obtain ⟨p,hp',ν,hν⟩ := extract_angular i μ hp
  have ha := hA.comp hp'.tendsto_atTop
  have hb := hp'.tendsto_atTop.eventually hN
  have hu := support_limit i (μs:=μ ∘ p) (a:=A ∘ p) (hp:=fun j => hp (p j)) hν
  refine ⟨p,hp',ν,hν,hu,scaledLaw_tendsto i (μs:=μ ∘ p) hτ ha (fun j => hp (p j)) hb hν,
    inverse_moment hτ ν hu hC ?_⟩
  intro s
  have hc := axis_angular_limit n hα hc₀ he ha τ s
  rw [← hs] at hc
  exact angular_identity i (μ := μ ∘ p) hτ (zero_le_one.trans hC.le)
    (fun j => hp (p j)) ha hb hν hc s ((hz s).comp hp'.tendsto_atTop)

end CLRT.Nuisance

