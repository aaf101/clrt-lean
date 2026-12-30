module

public import CLRT.InversionCoefficient
public import CLRT.InversionEquivariance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion for the circular parameter

The direction parametrization below is fixed independently of the true
line. Integrating the squared transverse signal over one half-circle
makes the lower bound independent of that true line.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Real

namespace CLRT.Inversion

variable {k : ℕ} {v : ℝ × ℝ} {u : Fin k → ℝ} {α ξ δ : ℝ} {φ ψ : Test Data}

/-- `cor:inversion`. A fixed angular parametrization, with arc measure
on the half-open period (0,π]. -/
def circular (t : ℝ) : ℝ × ℝ := (Real.cos t,Real.sin t)

theorem circular_unit (t : ℝ) : (circular t).1^2+(circular t).2^2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem circular_continuous : Continuous circular := by unfold circular; fun_prop

private theorem angle_exists (hv : v.1^2+v.2^2 = 1) : ∃ s, circular s = v := by
  let z : ℂ := ⟨v.1,v.2⟩
  have he : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq]; exact hv
  have hz : ‖z‖ = 1 := by nlinarith only [norm_nonneg z,he]
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hz.symm)
  refine ⟨z.arg,?_⟩
  rw [circular,Complex.cos_arg hn,Complex.sin_arg,hz,div_one,div_one]

private theorem transverse_sq (R s t : ℝ) :
    transverse R (circular s) (circular t)^2 = R^2 * Real.sin (t-s)^2 := by
  rw [transverse,circular,circular,Real.sin_sub]
  dsimp only
  ring

/-- `sec:setproof`. Integrating over the same fixed angle domain gives
the same squared-sine factor regardless of the true line. -/
theorem shifted_sine_sq (s : ℝ) :
    (∫ t, Real.sin (t-s)^2 ∂arc) = π/2 := by
  rw [arc,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_comp_sub_right (fun t => Real.sin t^2),
    integral_sin_sq,Real.sin_pi_sub,Real.cos_pi_sub,zero_sub,Real.sin_neg,Real.cos_neg]
  ring

private theorem integrable_exclusion {P : Measure (Columns k)} [IsProbabilityMeasure P]
    {E : Set (Columns k × ℝ)} (hE : MeasurableSet E) :
    Integrable (fun t => P.real (accepted E t)ᶜ) arc := by
  have hm : Measurable (fun t => P.real (accepted E t)ᶜ) :=
    (measurable_measure_prodMk_right (μ := P) hE.compl).ennreal_toReal
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- `cor:inversion`. The asserted quantitative reduction in expected arc
length holds simultaneously at every orientation of the signal. -/
theorem circular_gain (imp : Improvement k α ξ φ ψ δ)
    (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    {R : ℝ} (hR : 0 < R) (hu : colSq u = 1) (hv : v.1^2+v.2^2 = 1) :
    0 < π/2 * δ * R^2 * Real.exp (-(R^2)/2) ∧
    π/2 * δ * R^2 * Real.exp (-(R^2)/2) ≤
      length (signalLaw R u v) arc (confidence φ circular) -
      length (signalLaw R u v) arc (confidence ψ circular) := by
  obtain ⟨s,rfl⟩ := angle_exists hv
  let P := signalLaw R u (circular s)
  let D := δ * R^2 * Real.exp (-(R^2)/2)
  have hi : Integrable (fun t => Real.sin (t-s)^2) arc :=
    (show Continuous (fun t => Real.sin (t-s)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have he := measurable_confidence (k := k) φ circular_continuous
  have hf := measurable_confidence (k := k) ψ circular_continuous
  have h : (∫ t, D * Real.sin (t-s)^2 ∂arc) ≤
      length P arc (confidence φ circular) - length P arc (confidence ψ circular) := by
    rw [gain_integral he hf]
    apply integral_mono (hi.const_mul D)
      ((integrable_exclusion (P := P) hf).sub (integrable_exclusion he))
    intro t
    have ht := exclusion_gain imp hb hs R hu hv (p := circular) (circular_unit t)
    rw [transverse_sq] at ht
    exact le_trans (le_of_eq (by unfold D; ring)) ht
  rw [integral_const_mul,shifted_sine_sq] at h
  exact ⟨mul_pos (mul_pos (mul_pos (half_pos Real.pi_pos) imp.positive)
    (sq_pos_of_pos hR)) (Real.exp_pos _),le_trans (le_of_eq (by unfold D; ring)) h⟩

/-- `cor:inversion`. Similarity, symmetry, orthogonal equivariance and
the two conclusions about expected arc length. -/
structure CircularConclusions (k : ℕ) (α δ : ℝ) (φ ψ : Test Data) : Prop where
  borel : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), MeasurableSet (confidence (k := k) χ circular)
  similar : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ),
    v.1^2+v.2^2 = 1 → (signalLaw R u v).real {D | v ∈ lines χ D} = 1-α
  symmetric : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ (D : Columns k) (w : ℝ × ℝ),
    -w ∈ lines χ D ↔ w ∈ lines χ D
  invariant : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ H : Vec k ≃ₗᵢ[ℝ] Vec k,
    ∀ a b c d : ℝ, OrthogonalPair a b c d → ∀ (D : Columns k) (w : ℝ × ℝ),
      w ∈ lines χ D ↔
        transformDirection a b c d w ∈ lines χ (transformColumns H a b c d D)
  finite : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ (C : Coordinates) (D : Columns k),
    candidates (confidence χ (coefficient C)) D = coefficient C ⁻¹' lines χ D
  angular : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ D : Columns k,
    candidates (confidence χ circular) D = circular ⁻¹' lines χ D
  positive : ∀ (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ), 0 < R → colSq u = 1 → v.1^2+v.2^2 = 1 →
    0 < π/2 * δ * R^2 * Real.exp (-(R^2)/2) ∧
    π/2 * δ * R^2 * Real.exp (-(R^2)/2) ≤
      length (signalLaw R u v) arc (confidence φ circular) -
      length (signalLaw R u v) arc (confidence ψ circular)
  zero : ∀ χ ∈ ({φ,ψ} : Set (Test Data)), ∀ (u : Fin k → ℝ) (v : ℝ × ℝ),
    length (signalLaw 0 u v) arc (confidence χ circular) = π*(1-α)

theorem circular_conclusions (imp : Improvement k α ξ φ ψ δ)
    (hb : φ.Binary) (hs : CondSimilar α (asTest φ k)) :
    CircularConclusions k α δ φ ψ := by
  have tests (χ : Test Data) (hχ : χ ∈ ({φ,ψ} : Set (Test Data))) :
      χ.Binary ∧ CondSimilar α (asTest χ k) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hχ
    rcases hχ with rfl|rfl
    · exact ⟨hb,hs⟩
    · exact ⟨imp.binary,imp.size⟩
  refine ⟨fun χ _ => measurable_confidence χ circular_continuous,?_,
    fun χ _ => neg_mem_lines χ,fun χ _ H _ _ _ _ hg => lines_equivariant χ H hg,
    fun χ _ C => candidates_eq_lines χ (coefficient_unit C),
    fun χ _ => candidates_eq_lines χ circular_unit,
    fun _ _ _ hR hu hv => circular_gain imp hb hs hR hu hv,?_⟩
  · intro χ hχ R u v hv
    obtain ⟨t,rfl⟩ := angle_exists hv
    have h := true_coverage (tests χ hχ).1 (tests χ hχ).2 R u circular_continuous hv
    simp only [candidates_eq_lines χ circular_unit,mem_preimage] at h
    exact h
  · intro χ hχ u v
    obtain ⟨hc,ht⟩ := tests χ hχ
    exact zero_signal_arc (measurable_confidence χ circular_continuous)
      (fun t => exclusion_null hc ht (circular_unit t) (by simp [transverse]) u)

/-- Corollary `cor:inversion` for the actual calibrated CLRT and every
single statistic-based improvement supplied by `thm:main`. -/
theorem confidence_sets (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (imp : Improvement (n+2) α ξ (knownRule n hα) ψ δ) :
    (∀ (C : Coordinates) (β : ℝ) (w : Fin (n+2) → ℝ),
      CoefficientConclusions (n+2) α (knownRule n hα) ψ C β w) ∧
    CircularConclusions (n+2) α δ (knownRule n hα) ψ := by
  have hb : (knownRule n hα).Binary := clrt_binary (knownCritical_measurable n hα)
  have hs : CondSimilar α (asTest (knownRule n hα) (n+2)) := known_clrt_condSimilar n hα
  exact ⟨coefficient_conclusions 0 hα.2 imp hb hs,circular_conclusions imp hb hs⟩

end CLRT.Inversion
