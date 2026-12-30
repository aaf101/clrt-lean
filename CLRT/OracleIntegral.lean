module

public import CLRT.FirstRelative
public import CLRT.Oracle
import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology WithLp
namespace CLRT.Oracle
open Conditional (gaussian)
open FirstOrder

variable {k : ℕ}

theorem t_moment (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun t => Real.exp (c * colSq t))
      (gaussian (0 : Fin k → ℝ)) := by
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Vec k))
  have he : (gaussian (0 : Fin k → ℝ)).map (toLp 2) = stdGaussian (Vec k) :=
    map_pi_eq_stdGaussian
  rw [← he] at hi
  refine ⟨c,hc,?_⟩
  simpa only [Function.comp_def,norm_sq_col] using
    hi.comp_measurable (PiLp.continuous_toLp 2 _).measurable


/-- Integrate a pointwise second-column bound over its central error,
keeping the normalizing factor outside the Gaussian integral. -/
theorem integrate_second (ψ : Test (Columns k)) (m v : Fin k → ℝ)
    (r w : ℝ) {g : (Fin k → ℝ) → ℝ} (hi : Integrable g (gaussian 0))
    (h : ∀ t, r * (1 - (∫ s, ψ.reject (s,v+t) ∂gaussian m) - w) ≤ g t) :
    r * (1 - (∫ y, ψ.reject y ∂columnsLaw m v) - w) ≤ ∫ t, g t ∂gaussian 0 := by
  have hf := ψ.integrable ((gaussian m).prod (gaussian v))
  let F := fun T => ∫ s, ψ.reject (s,T) ∂gaussian m
  have hF : Integrable F (gaussian v) := hf.integral_prod_right
  have hmap : Measurable (fun t => v+t) := measurable_const.add measurable_id
  have hi' : Integrable (fun t => F (v+t)) (gaussian 0) := by
    rw [← shifted_gaussian v] at hF
    exact hF.comp_measurable hmap
  have he : (∫ y, ψ.reject y ∂columnsLaw m v) = ∫ t, F (v+t) ∂gaussian 0 := by
    rw [columnsLaw, integral_prod_symm _ hf]
    change (∫ T, F T ∂gaussian v) = _
    rw [← shifted_gaussian v] at hF ⊢
    exact integral_map hmap.aemeasurable hF.aestronglyMeasurable
  have ht := integral_mono (((integrable_const (1:ℝ)).sub hi' |>.sub
    (integrable_const w)).const_mul r) hi h
  rw [integral_const_mul, integral_sub' ((integrable_const _).sub hi') (integrable_const w),
    integral_sub' (integrable_const _) hi',integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at ht
  rw [he]
  exact ht

/-- When the first shift is at least as large in magnitude as the second,
the Gaussian envelope of `prop:firstorder` absorbs the squared signal. -/
theorem large_shift (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ (a b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 →
      b^2 ≤ a^2 → (a^2+b^2) * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a)
        ≤ K * Real.exp (-γ*a^2) := by
  obtain ⟨K,d,hK,hd,h⟩ := miss_bound (n+1) hα
  refine ⟨(4/d)*K,d/2,by positivity,by positivity,?_⟩
  intro a b u hu hb
  have hm : 0 ≤ miss (zStar hα) a := by rw [miss_eq_prob]; exact measureReal_nonneg
  have ht : a^2+b^2 ≤ 4/d * Real.exp (d/2*a^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hb hd.le, Real.add_one_le_exp (d/2*a^2)]
  refine (mul_le_mul_of_nonneg_left ((sub_le_self _ hm).trans (h a b u hu))
    (show 0 ≤ a^2+b^2 by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right ht (show 0 ≤ K * Real.exp (-d*a^2) by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,show d/2*a^2 + -d*a^2 = -(d/2)*a^2 by ring]

end CLRT.Oracle
