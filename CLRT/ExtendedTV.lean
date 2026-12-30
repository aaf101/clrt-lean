module

public import CLRT.Continuity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology

namespace CLRT.Extended
open Conditional (gaussian)
variable {n k : ℕ} {α ε : ℝ}


def ratio (m n : Fin k → ℝ) (p : Columns k) :=
  exp (-((colSq m + colSq n)/2)) * expPair m n p

theorem ratio_pos (m n : Fin k → ℝ) (p : Columns k) : 0 < ratio m n p :=
  mul_pos (exp_pos _) (exp_pos _)

theorem ratio_integrable (m n : Fin k → ℝ) : Integrable (ratio m n) (columnsLaw 0 0) :=
  (pair_integrable m n).const_mul _

theorem ratio_power (m n : Fin k → ℝ) (ψ : Test (Columns k)) :
    (∫ p, ψ.reject p ∂columnsLaw m n) = ∫ p, ψ.reject p * ratio m n p ∂columnsLaw 0 0 := by
  rw [pair_tilt,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => mul_left_comm _ _ _)

theorem ratio_mass (m n : Fin k → ℝ) : (∫ p, ratio m n p ∂columnsLaw 0 0) = 1 := by
  let ψ : Test (Columns k) := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa [ψ] using (ratio_power m n ψ).symm

theorem ratio_density (m n : Fin k → ℝ) :
    columnsLaw m n = (columnsLaw 0 0).withDensity (fun p => ENNReal.ofReal (ratio m n p)) := by
  ext A hA
  let ψ : Test (Columns k) := ⟨A.indicator 1,measurable_one.indicator hA,
    fun _ => by simp only [Set.indicator,Pi.one_apply]; split <;> simp⟩
  rw [withDensity_apply _ hA,← ofReal_integral_eq_lintegral_ofReal
    (ratio_integrable m n).integrableOn (ae_of_all _ fun p => (ratio_pos m n p).le),
    ← integral_indicator hA,← ENNReal.ofReal_toReal (measure_ne_top (columnsLaw m n) A)]
  congr 1
  change (columnsLaw m n).real A = _
  rw [← integral_indicator_one hA]
  change (∫ p, ψ.reject p ∂columnsLaw m n) = _
  rw [ratio_power]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ A <;> simp [ψ,hp]

theorem tv_ratio (m n : Fin k → ℝ) :
    tvDist (columnsLaw m n) (columnsLaw 0 0) =
      ∫ p, |1-ratio m n p| ∂columnsLaw 0 0 := by
  have hm : Measurable (fun p => ENNReal.ofReal (ratio m n p)) := by
    unfold ratio expPair colDot
    fun_prop
  have hi : Integrable (fun p => ENNReal.ofReal (ratio m n p)) (columnsLaw 0 0) :=
    (ratio_integrable m n).mono_eNorm hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.eNorm_of_nonneg (ratio_pos m n p).le]
      exact le_rfl)
  rw [ratio_density,tvDist_withDensity_self_eq_integral hi]
  simp only [ENNReal.toReal_ofReal (ratio_pos m n _).le]

theorem tv_overlap (m n : Fin k → ℝ) :
    tvDist (columnsLaw m n) (columnsLaw 0 0) =
      2 - 2 * ∫ p, min 1 (ratio m n p) ∂columnsLaw 0 0 := by
  have hi : Integrable (fun p => min 1 (ratio m n p)) (columnsLaw 0 0) :=
    (integrable_const _).inf (ratio_integrable m n)
  have he (p : Columns k) : |1-ratio m n p| =
      (1 + ratio m n p) - 2 * min 1 (ratio m n p) := by
    rcases le_total 1 (ratio m n p) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tv_ratio,he]
  have hc : Integrable (fun p => 1 + ratio m n p) (columnsLaw 0 0) :=
    (integrable_const (1:ℝ)).add (ratio_integrable m n)
  rw [integral_sub hc (hi.const_mul 2),
    integral_add (integrable_const _) (ratio_integrable m n),
    integral_const_mul,ratio_mass,integral_const,probReal_univ,one_smul]
  norm_num

theorem power_difference (m n : Fin k → ℝ) (ψ : Test (Columns k)) :
    |(∫ p, ψ.reject p ∂columnsLaw m n) - (∫ p, ψ.reject p ∂columnsLaw 0 0)| ≤
      tvDist (columnsLaw m n) (columnsLaw 0 0) := by
  rw [abs_sub_comm,ratio_power m n,tv_ratio,← integral_sub (ψ.integrable _)
    (ψ.mul_integrable (ratio_integrable m n)),← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const 1).sub (ratio_integrable m n)).abs
    (ae_of_all _ fun p => ?_)
  simp only [norm_eq_abs]
  rw [← mul_one (ψ.reject p),mul_assoc,one_mul,← mul_sub,abs_mul,
    abs_of_nonneg (ψ.bounds p).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (ψ.bounds p).2

/-- The likelihood ratio has mean one, so it suffices to control its
overlap with the constant one. The latter integrand is bounded. -/
theorem continuous_tv (k : ℕ) :
    Continuous (fun m : Columns k => tvDist (columnsLaw m.1 m.2) (columnsLaw 0 0)) := by
  simp_rw [tv_overlap]
  refine continuous_const.sub (continuous_const.mul ?_)
  rw [continuous_iff_continuousAt]
  intro m
  refine continuousAt_of_dominated ?_ ?_ (integrable_const (1:ℝ)) ?_
  · refine Eventually.of_forall fun x => ?_
    exact ((integrable_const _).inf (ratio_integrable x.1 x.2)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun p => by
      rw [norm_eq_abs,abs_of_nonneg (le_min zero_le_one (ratio_pos _ _ p).le)]
      exact min_le_left _ _
  · refine ae_of_all _ fun p => ?_
    unfold ratio colSq expPair colDot
    fun_prop

/-- `sec:infinity`. At any fixed coefficient the joint reduced-form law
converges in total variation to the central experiment as the first
stage vanishes. -/
theorem total_variation (C : Coordinates) (k : ℕ) (β : ℝ) :
    Tendsto (fun v => tvDist (structuralLaw C k (β,v)) (columnsLaw 0 0)) (𝓝 0) (𝓝 0) := by
  let f (v : Fin k → ℝ) := ((C.r₁ * (β-C.β₀)) • v,(C.r₂+C.r₃*(β-C.β₀)) • v)
  have hf : Continuous f := by unfold f; fun_prop
  simpa only [Function.comp_def,f,structuralLaw,smul_zero,tvDist_self] using
    ((continuous_tv k).comp hf).tendsto 0

/-- The size identity at zero and the same total variation bound apply
to every similar randomized test, uniformly over the class. -/
theorem similar_bound {C : Coordinates} {ψ : Test (Columns k)}
    (hψ : Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ)
    (θ : ℝ × (Fin k → ℝ)) :
    |power (structuralLaw C k) ψ θ - α| ≤
      tvDist (structuralLaw C k θ) (columnsLaw 0 0) := by
  have he : (∫ p, ψ.reject p ∂columnsLaw 0 0) = α := by
    simpa [power,structuralLaw] using hψ (C.β₀,0) rfl
  rw [← he]
  exact power_difference _ _ _

theorem uniform_similar (C : Coordinates) (k : ℕ) (β : ℝ) (α : ℝ) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℝ), ∀ ψ : Test (Columns k),
      Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ →
      |power (structuralLaw C k) ψ (β,v) - α| < ε := by
  filter_upwards [(total_variation C k β).eventually (gt_mem_nhds hε)] with v hv
  exact fun _ h => (similar_bound h _).trans_lt hv

theorem continuous_structural_tv (C : Coordinates) (k : ℕ) :
    Continuous (fun θ => tvDist (structuralLaw C k θ) (columnsLaw 0 0)) := by
  let f (θ : ℝ × (Fin k → ℝ)) :=
    ((C.r₁ * (θ.1-C.β₀)) • θ.2,(C.r₂+C.r₃*(θ.1-C.β₀)) • θ.2)
  have hf : Continuous f := by unfold f; fun_prop
  simpa only [Function.comp_def,f,structuralLaw] using (continuous_tv k).comp hf

theorem continuous_structural_power (C : Coordinates) (ψ : Test (Columns k)) :
    Continuous (fun θ => power (structuralLaw C k) ψ θ) := by
  let f (θ : ℝ × (Fin k → ℝ)) :=
    ((C.r₁ * (θ.1-C.β₀)) • θ.2,(C.r₂+C.r₃*(θ.1-C.β₀)) • θ.2)
  have hf : Continuous f := by unfold f; fun_prop
  simpa only [Function.comp_def,f,structuralLaw,power] using (continuous_power ψ).comp hf

end CLRT.Extended

