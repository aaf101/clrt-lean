module

public import CLRT.ArcDefs

/-! Integrating inclusion probabilities over lines of fixed angular measure. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

private def accepts (τ : Test (Columns k)) := {D | τ.reject D = 0}

private theorem accepts_meas (τ : Test (Columns k)) :
    MeasurableSet (accepts τ) := measurableSet_eq_fun τ.measurable measurable_const

theorem prob_changed (hφ : φ.Binary) (hψ : ψ.Binary)
    (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) {t : ℝ} (ht : (p t).1^2+(p t).2^2 = 1) :
    (Inversion.signalLaw R u v).real (symmDiff (accepted (invert ψ p) t)
      (accepted (invert φ p) t)) =
    disagreement (columnsLaw (transverse R v (p t) • u) (axial R v (p t) • u)) ψ φ := by
  let E := symmDiff (accepts ψ) (accepts φ)
  have hm : MeasurableSet E := (accepts_meas ψ).symmDiff (accepts_meas φ)
  change (Inversion.signalLaw R u v).real (oriented (p t) ⁻¹' E) = _
  rw [(oriented_law R u v ht).measureReal_preimage hm.nullMeasurableSet,
    ← integral_indicator_one hm, disagreement]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rcases hψ x with hx|hx <;> rcases hφ x with hy|hy <;>
    simp [indicator,E,mem_symmDiff,accepts,hx,hy]

theorem prob_exclusion (hψ : ψ.Binary) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ)
    {t : ℝ} (ht : (p t).1^2+(p t).2^2 = 1) :
    (Inversion.signalLaw R u v).real (accepted (invert ψ p) t)ᶜ =
      ∫ x, ψ.reject x ∂columnsLaw (transverse R v (p t) • u) (axial R v (p t) • u) := by
  change (Inversion.signalLaw R u v).real (oriented (p t) ⁻¹' (accepts ψ)ᶜ) = _
  have hm := (accepts_meas ψ).compl
  rw [(oriented_law R u v ht).measureReal_preimage hm.nullMeasurableSet,
    ← integral_indicator_one hm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rcases hψ x with hx|hx <;> simp [indicator,accepts,hx]

/-- `sec:arcproof`. Expected length is the integral of the acceptance probability. -/
theorem expected_integral (hψ : ψ.Binary) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) :
    expected ψ R u v = ∫ t, 1 -
      (∫ x, ψ.reject x ∂columnsLaw (transverse R v (circular t) • u)
        (axial R v (circular t) • u)) ∂arc := by
  have hm := measurable_invert ψ circular_continuous
  rw [expected, length_integral hm]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hs : MeasurableSet (accepted (invert ψ circular) t) := measurable_prodMk_right hm
  dsimp only
  rw [← prob_exclusion hψ R u v (p := circular) (circular_unit t),
    probReal_compl_eq_one_sub hs, sub_sub_cancel]
  rfl

theorem reduction_integral (hφ : φ.Binary) (hψ : ψ.Binary) (R : ℝ)
    (u : Fin k → ℝ) (v : ℝ × ℝ) :
    reduction φ ψ R u v =
      ∫ t, gain (columnsLaw (transverse R v (circular t) • u)
        (axial R v (circular t) • u)) ψ φ ∂arc := by
  rw [reduction, expected, expected, gain_integral
    (measurable_invert φ circular_continuous) (measurable_invert ψ circular_continuous)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [prob_exclusion hψ R u v (circular_unit t), prob_exclusion hφ R u v (circular_unit t)]
  rfl

theorem changed_integral (hφ : φ.Binary) (hψ : ψ.Binary) (R : ℝ)
    (u : Fin k → ℝ) (v : ℝ × ℝ) :
    changed φ ψ R u v =
      ∫ t, disagreement (columnsLaw (transverse R v (circular t) • u)
        (axial R v (circular t) • u)) ψ φ ∂arc := by
  rw [changed, disagreement_integral (measurable_invert φ circular_continuous)
    (measurable_invert ψ circular_continuous)]
  exact integral_congr_ae (ae_of_all _ fun t =>
    prob_changed hφ hψ R u v (p := circular) (circular_unit t))

end CLRT.Arc
