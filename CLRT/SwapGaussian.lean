module

public import CLRT.SwapGaussianTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.Swap
open Conditional (gaussian)
variable {k : ℕ}

/-- `sec:logproof`. The Gaussian weight is bounded by one. -/
theorem exp_q_integrable (m : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun T => Real.exp (-s*colSq T)) (gaussian m) := by
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold colSq; fun_prop) 1
  refine ae_of_all _ fun T => ?_
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem lost_mass (m : Fin k → ℝ) (q₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ T in {T | q₀ ≤ colSq T}ᶜ, Real.exp (-s*colSq T) ∂gaussian m) ≤
      Real.exp q₀ * ∫ T, Real.exp (-(s+1)*colSq T) ∂gaussian m := by
  have hi := (exp_q_integrable m (show 0 < s+1 by positivity)).const_mul (Real.exp q₀)
  have hm : MeasurableSet {T : Fin k → ℝ | q₀ ≤ colSq T} :=
    measurableSet_le measurable_const (by unfold colSq; fun_prop)
  rw [← integral_const_mul]
  refine le_trans (setIntegral_mono_on (exp_q_integrable m hs).integrableOn
    hi.integrableOn hm.compl ?_) (setIntegral_le_integral hi
      (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  intro T h
  have ht : colSq T < q₀ := lt_of_not_ge h
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [ht]

private theorem exp_compare (A : ℝ) {B s t : ℝ} (hB : 0 < B) (hst : s < t) :
    ∀ᶠ R : ℝ in atTop, A * Real.exp (-t*R^2) ≤ B * Real.exp (-s*R^2) := by
  have h : Tendsto (fun R : ℝ => A * Real.exp (-((t-s)*R^2))) atTop (𝓝 0) := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_mul_atTop
        (sub_pos.mpr hst))).const_mul A
    simpa only [mul_zero,Function.comp_def] using he
  filter_upwards [h.eventually (gt_mem_nhds hB)] with R hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hR.le (Real.exp_pos _).le)
  rw [mul_assoc A,← Real.exp_add]
  exact le_of_eq (by ring_nf)

/-- `sec:logproof`. Truncating below a fixed q₀ loses a vanishing
fraction of the tilted mass, uniformly in the signal direction. -/
theorem truncation_fraction (k : ℕ) (q₀ : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ u : Fin k → ℝ, colSq u = 1 →
      (1-ε) * ((Real.sqrt (1+2*s))⁻¹ ^ k * Real.exp (-(s/(1+2*s))*R^2)) ≤
        ∫ T in {T | q₀ ≤ colSq T}, Real.exp (-s*colSq T) ∂gaussian (R • u) := by
  have hs' : 0 < s+1 := by positivity
  have he : s/(1+2*s) < (s+1)/(1+2*(s+1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hc := exp_compare (Real.exp q₀ * (Real.sqrt (1+2*(s+1)))⁻¹ ^ k)
    (show 0 < ε * (Real.sqrt (1+2*s))⁻¹ ^ k by positivity) he
  filter_upwards [hc] with R hR
  intro u hu
  have hm : MeasurableSet {T : Fin k → ℝ | q₀ ≤ colSq T} :=
    measurableSet_le measurable_const (by unfold colSq; fun_prop)
  have h₁ := integral_add_compl hm (exp_q_integrable (R • u) hs)
  have h₂ := lost_mass (R • u) q₀ hs
  rw [exp_q _ hs,colSq_smul,hu,mul_one] at h₁
  rw [exp_q _ hs',colSq_smul,hu,mul_one,← mul_assoc] at h₂
  linarith only [h₁,h₂,hR]

/-- `sec:logproof`. Keeping half the normalizing factor suffices for
the lower bound on disagreement after the exchange. -/
theorem tail_q (k : ℕ) (q₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin k → ℝ, colSq u = 1 →
      c * Real.exp (-(s/(1+2*s))*R^2) ≤
        ∫ T in {T | q₀ ≤ colSq T}, Real.exp (-s*colSq T) ∂gaussian (R • u) := by
  refine ⟨(1-1/2) * (Real.sqrt (1+2*s))⁻¹ ^ k, mul_pos (by norm_num) (by positivity),?_⟩
  filter_upwards [truncation_fraction k q₀ hs (by norm_num : (0:ℝ) < 1/2)] with R hR
  intro u hu
  rw [mul_assoc]
  exact hR u hu

end CLRT.Swap
