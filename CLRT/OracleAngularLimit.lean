module

public import CLRT.OracleAngularLimitPath
public import CLRT.OracleProjection
public import CLRT.PoleCalibrationMoments
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory
namespace CLRT.Oracle
open Conditional (gaussian)
variable {k : ℕ}

private theorem central_squared_projection (u : Fin k → ℝ) (hu : colSq u = 1) :
    (gaussian 0).map (fun s => (colDot u s)^2) = chiSqLaw 1 := by
  have hd : Measurable (colDot u) := by unfold colDot; fun_prop
  rw [show (fun s => (colDot u s)^2) = (fun x : ℝ => x^2) ∘ colDot u from rfl,
    ← Measure.map_map (by fun_prop) hd,projection_law u hu,chiSqLaw_one]
  simp [colDot]

private theorem central_moments (n : ℕ) {f : (Fin k → ℝ) → ℝ}
    (hf : Measurable f) (he : (gaussian 0).map f = chiSqLaw (n+1)) :
    Integrable f (gaussian 0) ∧ (∫ s, f s ∂gaussian 0) = ↑n + 1 := by
  have hi := Scale.chi_id_integrable (n+1)
  have hm := Scale.chi_mean n
  rw [← he] at hi hm
  rw [integral_map hf.aemeasurable hi.aestronglyMeasurable] at hm
  exact ⟨hi.comp_measurable hf,hm⟩

private theorem perp_moments (u : Fin k → ℝ) (hu : colSq u = 1) :
    Integrable (perp u) (gaussian 0) ∧ (∫ s, perp u s ∂gaussian 0) = (k:ℝ) - 1 := by
  cases k with
  | zero => simp [colSq] at hu
  | succ n =>
    obtain ⟨h₁,e₁⟩ := central_moments (k := n+1) n (f := colSq) (by unfold colSq; fun_prop) rfl
    obtain ⟨h₂,e₂⟩ := central_moments 0 (by unfold colDot; fun_prop)
      (central_squared_projection u hu)
    refine ⟨h₁.sub h₂,?_⟩
    unfold perp
    rw [integral_sub h₁ h₂,e₁,e₂]
    simp

/-- Appendix `sec:dirproof`. The squared orthogonal component of
a Gaussian error is integrable. -/
theorem perp_integrable (u : Fin k → ℝ) (hu : colSq u = 1) :
    Integrable (perp u) (gaussian 0) :=
  (perp_moments u hu).1

/-- Appendix `sec:dirproof`. Projecting out the line removes one unit
of expected squared noise, so the leading cutoff perturbation has mean zero. -/
theorem perp_integral (u : Fin k → ℝ) (hu : colSq u = 1) :
    (∫ s, perp u s ∂gaussian 0) = (k:ℝ) - 1 :=
  (perp_moments u hu).2

end CLRT.Oracle
