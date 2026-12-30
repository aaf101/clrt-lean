module

public import CLRT.SwitchSlice
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Switch
open Conditional

private theorem conditional_measurable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (conditional n hα) := by
  have hm : Measurable F := (chiCalibration 0).continuous.measurable
  have hc := knownCritical_measurable n hα
  have he : Measurable (fun p : ℝ × ℝ =>
      |F (Rates.boundary (knownCritical n α) p.1 p.2) - F ((zStar hα)^2)|) := by
    unfold Rates.boundary
    fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable

/-- `prop:switch`. At a null second-column mean Ru the exact disagreement
is the mixture of the conditional expression over q=(R+Y)²+W. The right
side is independent of the unit direction u. -/
theorem clrt_lm_formula (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (R : ℝ) :
    Rates.disagreement (columnsLaw 0 (R • u)) (asTest (knownRule n hα) (n+2)) (lm (n+2) hα) =
      ∫ p, conditional n hα ((R+p.1)^2+p.2) ∂(gaussianReal 0 1).prod (chiSqLaw (n+1)) := by
  have hi := (((asTest (knownRule n hα) (n+2)).integrable (columnsLaw 0 (R • u))).sub
    ((lm (n+2) hα).integrable (columnsLaw 0 (R • u)))).abs
  simp only [Pi.sub_apply] at hi
  have hm := (conditional_measurable n hα).stronglyMeasurable
  have hs : Measurable (colSq (ι := Fin (n+2))) := by unfold colSq; fun_prop
  have hp : Measurable (fun p : ℝ × ℝ => (R+p.1)^2+p.2) := by fun_prop
  rw [Rates.disagreement,columnsLaw,integral_prod_symm _ hi,
    ← integral_map_of_stronglyMeasurable hp hm,← q_law u hu R,
    integral_map_of_stronglyMeasurable hs hm]
  apply integral_congr_ae
  filter_upwards [(gaussian_ac (R • u) 0).ae_le (norm_positive_ae 0)] with T hT
  exact conditional_formula n hα T hT

/-- `prop:switch`. The CLRT and LM disagreement limit holds for every
choice of direction at every R. Here only the restriction 0<α<1 is needed. -/
theorem clrt_lm_uniform (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u : ℝ → Fin (n+2) → ℝ) (hu : ∀ R, colSq (u R) = 1) :
    Tendsto (fun R : ℝ => R^2 * Rates.disagreement (columnsLaw 0 (R • u R))
      (asTest (knownRule n hα) (n+2)) (lm (n+2) hα)) atTop (𝓝 (constant n hα)) := by
  exact (mixed_limit n hα).congr fun R => congrArg (R^2 * ·)
    (clrt_lm_formula n hα (u R) (hu R) R).symm

/-- `prop:switch`. The fixed-direction specialization of the limit. -/
theorem clrt_lm_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    Tendsto (fun R : ℝ => R^2 * Rates.disagreement (columnsLaw 0 (R • u))
      (asTest (knownRule n hα) (n+2)) (lm (n+2) hα)) atTop (𝓝 (constant n hα)) :=
  clrt_lm_uniform n hα (fun _ => u) (fun _ => hu)

end CLRT.Switch
