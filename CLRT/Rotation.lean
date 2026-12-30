module

public import CLRT.Experiment
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace
namespace CLRT
open Conditional (gaussian)

variable {k : ℕ}
abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

def rotate (H : Vec k ≃ₗᵢ[ℝ] Vec k) (t : Fin k → ℝ) : Fin k → ℝ :=
  (H (toLp 2 t)).ofLp

theorem rotate_measurable (H : Vec k ≃ₗᵢ[ℝ] Vec k) : Measurable (rotate H) :=
  ((PiLp.continuous_ofLp 2 _).comp (H.continuous.comp (PiLp.continuous_toLp 2 _))).measurable

/-- `eq:experiment`. A centered Gaussian column has an isotropic law. -/
theorem rotate_gaussian (H : Vec k ≃ₗᵢ[ℝ] Vec k) :
    (gaussian 0).map (rotate H) = gaussian 0 := by
  have hm := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable
  have hn := (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable
  have he : (gaussian (0 : Fin k → ℝ)).map (toLp 2) = stdGaussian (Vec k) :=
    map_pi_eq_stdGaussian
  change (gaussian 0).map (ofLp ∘ (H ∘ toLp 2)) = gaussian 0
  rw [← Measure.map_map hn (H.continuous.measurable.comp hm),
    ← Measure.map_map H.continuous.measurable hm, he, stdGaussian_map, ← he,
    Measure.map_map hn hm]
  exact Measure.map_id

private theorem dot_eq (s t : Fin k → ℝ) :
    colDot s t = inner ℝ (toLp 2 s : Vec k) (toLp 2 t) := by
  simp [PiLp.inner_apply, colDot, mul_comm]

theorem rotate_dot (H : Vec k ≃ₗᵢ[ℝ] Vec k) (s t : Fin k → ℝ) :
    colDot (rotate H s) (rotate H t) = colDot s t := by
  rw [dot_eq, dot_eq]
  exact H.inner_map_map _ _

theorem norm_sq_col (s : Fin k → ℝ) : ‖(toLp 2 s : Vec k)‖ ^ 2 = colSq s := by
  simp [EuclideanSpace.norm_sq_eq, colSq, Real.norm_eq_abs]

/-- `sec:conditional`. Reflect across the perpendicular bisector to align
any two realizations of T with the same length, including the zero vector. -/
theorem rotate_exists (s t : Fin k → ℝ) (h : colSq s = colSq t) :
    ∃ H : Vec k ≃ₗᵢ[ℝ] Vec k, rotate H s = t := by
  have he : ‖(toLp 2 s : Vec k)‖ = ‖(toLp 2 t : Vec k)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (toLp 2 s : Vec k)),
      ← Real.sqrt_sq (norm_nonneg (toLp 2 t : Vec k)), norm_sq_col, norm_sq_col, h]
  exact ⟨_, congrArg ofLp (Submodule.reflection_sub he)⟩

/-- `sec:dual`. Under the null, the conditional rejection probability of
any rule of (q, |z|, d) depends on t only through its squared length. -/
theorem conditional_radial (ψ : Test Data) (s t : Fin k → ℝ) (h : colSq s = colSq t) :
    conditionalRejection (asTest ψ k) s = conditionalRejection (asTest ψ k) t := by
  obtain ⟨H, rfl⟩ := rotate_exists s t h
  let f := fun x => (asTest ψ k).reject (x, rotate H s)
  have hf : Measurable f :=
    (asTest ψ k).measurable.comp (measurable_id.prodMk measurable_const)
  have he : (∫ x, f x ∂gaussian 0) = ∫ x, f (rotate H x) ∂gaussian 0 := by
    simpa only [rotate_gaussian] using
      (integral_map_of_stronglyMeasurable (μ := gaussian 0) (rotate_measurable H)
        hf.stronglyMeasurable)
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae (ae_of_all _ fun x =>
    (simultaneous_rotation ψ x s _ (rotate_dot H)).symm)

def aligned (j : Fin k) (q : ℝ) (i : Fin k) : ℝ := if i = j then Real.sqrt q else 0

theorem aligned_measurable (j : Fin k) : Measurable (aligned j) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = j
  · simpa [aligned, h] using Real.continuous_sqrt.measurable
  · simp [aligned, h]

theorem aligned_sq (j : Fin k) (s : Fin k → ℝ) : colSq (aligned j (colSq s)) = colSq s := by
  have hn : 0 ≤ colSq s := Finset.sum_nonneg fun i _ => sq_nonneg (s i)
  simpa [colSq, aligned, ite_pow] using Real.sq_sqrt hn

/-- `eq:size`. No ancillary assumption on the rotation or the conditional
null law is needed once the calibrated moments hold for the central law. -/
theorem calibrated_condSimilar (hk : 0 < k) {α : ℝ} {φ : Data → ℝ} {D : Set Data}
    (ψ : Test Data) (h : ψ.reject ∈ calibratedTests (centralData k) coordQ α D φ) :
    CondSimilar α (asTest ψ k) := by
  let j : Fin k := ⟨0, hk⟩
  have hm : Measurable (conditionalRejection (asTest ψ k)) :=
    (asTest ψ k).measurable.stronglyMeasurable.integral_prod_left'.measurable
  exact conditional_size_of_q_moments ψ h ⟨_, hm.comp (aligned_measurable j),
    fun t => conditional_radial ψ t _ (aligned_sq j t).symm⟩

end CLRT
