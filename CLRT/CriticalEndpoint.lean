module

public import CLRT.CriticalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering the integral at the endpoint

For the zero-angle identity in `sec:rapid`, convergence of the integrals
first gives integrability of the limiting kernel by Fatou. The common
positive logarithmic slope then excludes loss of mass in the limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric CLRT.Singularity
namespace CLRT.Critical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ → ℂ}
  {x r b M : ℝ} {a : ℂ}

private theorem endpoint_fatou (hi : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ)
    (hp : ∀ᶠ t : ℝ in 𝓝[<] x, ∀ p, ‖F p t‖ = (F p t).re)
    (hc : ∀ p, Tendsto (fun t : ℝ => F p t) (𝓝[<] x) (𝓝 (F p x)))
    (hl : Tendsto (fun t : ℝ => ∫ p, F p t ∂μ) (𝓝[<] x) (𝓝 a)) :
    Integrable (fun p => F p x) μ := by
  classical
  let G (t : ℝ) := if Integrable (fun p => F p t) μ then (fun p => F p t) else 0
  have hG (t) : Integrable (G t) μ := by
    unfold G
    split
    · assumption
    · exact integrable_zero _ _ _
  have ht (p) : Tendsto (fun t => G t p) (𝓝[<] x) (𝓝 (F p x)) := by
    refine (hc p).congr' ?_
    filter_upwards [hi] with t h
    simp [G,h]
  refine ⟨aestronglyMeasurable_of_tendsto_ae (𝓝[<] x)
    (fun t => (hG t).aestronglyMeasurable) (ae_of_all _ ht),?_⟩
  have he : Tendsto (fun t => ∫⁻ p, ‖G t p‖ₑ ∂μ) (𝓝[<] x) (𝓝 (ENNReal.ofReal a.re)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp hl)).congr' ?_
    filter_upwards [hi,hp] with t h h'
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hG t)]
    simp only [Function.comp_apply,G,h,ite_true,h']
    exact congrArg ENNReal.ofReal (integral_re h).symm
  rw [hasFiniteIntegral_iff_eNorm]
  have h := lintegral_liminf_le' (μ := μ) (u := 𝓝[<] x)
    (fun t => (hG t).aestronglyMeasurable.eNorm)
  simp_rw [fun p => (ht p).eNorm.liminf_eq] at h
  exact h.trans_lt (he.liminf_eq.symm ▸ ENNReal.ofReal_lt_top)

theorem kernel_growth {f h : ℂ → ℂ} {P t : ℝ}
    (hc : Control f h P x r b M) (hb : 0 < b)
    (ht : t ∈ Ioo (x-r) x) : ‖f t‖ = (f t).re ∧ ‖f t‖ ≤ ‖f x‖ := by
  have hi (u : ℝ) (hu : u ∈ Icc t x) : (u:ℂ) ∈ closedBall (x:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [ht.1,hu.1]
  obtain ⟨h₁,h₂⟩ := hc.real_pos _ (hi t (left_mem_Icc.mpr ht.2.le))
  have he : ((f t).re:ℂ) = f t := Complex.ext rfl (by simp [h₁])
  refine ⟨(congrArg norm he.symm).trans (Complex.norm_of_nonneg h₂.le),?_⟩
  have h₃ := real_growth hc.pos ht.2.le (fun u hu => hc.analytic _ (hi u hu))
    (fun u hu => hc.real_pos _ (hi u hu)) (fun u hu => hc.deriv_eq _ (hi u hu))
    (fun u hu => hc.slope _ (hi u hu))
  exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_pos hc.pos hb).le (sub_nonneg.mpr ht.2.le)))).trans h₃

/-- Positive controlled kernels attain their limiting integral at the
endpoint if that limit is finite. Each earlier section is bounded by
the endpoint section as soon as both are in the common disk. -/
theorem endpoint (hr : 0 < r) (hb : 0 < b)
    (hf : ∀ p, ∃ h P, Control (F p) h P x r b M)
    (hi : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ)
    (hl : Tendsto (fun t : ℝ => ∫ p, F p t ∂μ) (𝓝[<] x) (𝓝 a)) :
    Integrable (fun p => F p x) μ ∧ (∫ p, F p x ∂μ) = a := by
  have he : ∀ᶠ t : ℝ in 𝓝[<] x, ∀ p,
      ‖F p t‖ = (F p t).re ∧ ‖F p t‖ ≤ ‖F p x‖ := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x hr)] with t ht
    intro p
    obtain ⟨_,_,h⟩ := hf p
    exact kernel_growth h hb ht
  have hc (p) : Tendsto (fun t : ℝ => F p t) (𝓝[<] x) (𝓝 (F p x)) := by
    obtain ⟨_,_,h⟩ := hf p
    exact ((h.analytic _ (mem_closedBall_self hr.le)).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto x)).mono_left nhdsWithin_le_nhds
  have hi' := endpoint_fatou hi (he.mono (fun _ h p => (h p).1)) hc hl
  exact ⟨hi',tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖F p x‖) (hi.mono (fun _ h => h.aestronglyMeasurable))
    (he.mono (fun _ h => ae_of_all _ fun p => (h p).2)) hi'.norm (ae_of_all _ hc)) hl⟩

/-- Uniform thresholds for both the endpoint identity and the
subsequent secant continuation in `sec:rapid`. -/
structure Cutoffs (x r b M δ P₀ : ℝ) : Prop where
  angle : 0 < δ
  large : 0 < P₀
  extend : Extends x r b M δ P₀
  control : ∃ d β A : ℝ, 0 < d ∧ 0 < β ∧ ∀ T : Term, T.Regular x r b M δ P₀ →
    ∃ h P, Control T.kernel h P x d β A

theorem cutoffs (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M)
    (hx : x ∈ Icc (1:ℝ) 2) : ∃ δ P₀ : ℝ, Cutoffs x r b M δ P₀ := by
  obtain ⟨δ₁,P₁,d,β,A,hδ₁,hP₁,hd,hβ,_,h₁⟩ := kernel_control hr hb hM
  obtain ⟨δ₂,P₂,hδ₂,hP₂,h₂⟩ := extends_at_endpoint hr hb hM
  have hp := hP₁.trans_le (le_max_left P₁ P₂)
  refine ⟨min δ₁ δ₂,max P₁ P₂,lt_min hδ₁ hδ₂,hp,?_,d,β,A,hd,hβ,?_⟩
  · intro X Y _ _ m _ n U V g hu hv
    have hh (T : Term) (ht : T.Regular x r b M (min δ₁ δ₂) (max P₁ P₂)) :
        T.Regular x r b M δ₂ P₂ :=
      {ht with large := (le_max_right _ _).trans ht.large
               log_bound := ht.log_bound.trans (mul_le_mul_of_nonneg_right
                 (min_le_right _ _) (hp.le.trans ht.large))}
    exact h₂ x hx m n U V g (fun p => hh _ (hu p)) (fun p => hh _ (hv p))
  · intro T ht
    obtain ⟨h,hc⟩ := h₁ x hx T
      {ht with large := (le_max_left _ _).trans ht.large
               log_bound := ht.log_bound.trans (mul_le_mul_of_nonneg_right
                 (min_le_left _ _) (hp.le.trans ht.large))}
    exact ⟨h,T.P,hc⟩

end CLRT.Critical
