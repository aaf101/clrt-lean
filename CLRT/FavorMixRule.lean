module

public import CLRT.FavorTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed three-way mixture and its size and power identities in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n k : ℕ} {α ζ : ℝ} {ψ χ ρ : Test (Columns k)}

/-- Fixed weights with a spare coefficient ζ in `sec:angular`. -/
def trio (ψ χ ρ : Test (Columns k)) {ζ : ℝ} (hζ : 0 < ζ) : Test (Columns k) where
  reject p := (ψ.reject p + χ.reject p + ζ * ρ.reject p)/(2+ζ)
  measurable := ((ψ.measurable.add χ.measurable).add
    (measurable_const.mul ρ.measurable)).div_const _
  bounds p := by
    obtain ⟨h₁,h₂⟩ := ψ.bounds p
    obtain ⟨h₃,h₄⟩ := χ.bounds p
    obtain ⟨h₅,h₆⟩ := ρ.bounds p
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩


theorem trio_similar (hψ : CondSimilar α ψ) (hχ : CondSimilar α χ)
    (hρ : CondSimilar α ρ) (hζ : 0 < ζ) : CondSimilar α (trio ψ χ ρ hζ) := by
  intro m
  filter_upwards [hψ m,hχ m,hρ m] with T h₁ h₂ h₃
  have hi (τ : Test (Columns k)) :
      Integrable (fun S => τ.reject (S,T)) (Conditional.gaussian 0) :=
    (integrable_const (1:ℝ)).mono'
      (τ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun S => by
        rw [Real.norm_eq_abs,abs_of_nonneg (τ.bounds _).1]
        exact (τ.bounds _).2)
  have hj : Integrable (fun S => ψ.reject (S,T) + χ.reject (S,T)) (Conditional.gaussian 0) :=
    (hi ψ).add (hi χ)
  unfold conditionalRejection at *
  simp only [trio,integral_div,integral_add hj ((hi ρ).const_mul _),
    integral_add (hi ψ) (hi χ),integral_const_mul,h₁,h₂,h₃]
  field_simp
  ring


theorem trio_gain (ψ χ ρ φ : Test (Columns k)) (hζ : 0 < ζ)
    (μ : Measure (Columns k)) [IsProbabilityMeasure μ] :
    gain μ (trio ψ χ ρ hζ) φ = (gain μ ψ φ + gain μ χ φ + ζ * gain μ ρ φ)/(2+ζ) := by
  have hi : Integrable (fun p => ψ.reject p + χ.reject p) μ :=
    (ψ.integrable μ).add (χ.integrable μ)
  simp only [trio,gain,integral_div,integral_add hi ((ρ.integrable μ).const_mul _),
    integral_add (ψ.integrable μ) (χ.integrable μ),integral_const_mul]
  field_simp
  ring


private theorem neg_shift (m : Fin k → ℝ) :
    (Conditional.gaussian m).map Neg.neg = Conditional.gaussian (-m) :=
  rotate_shift (LinearIsometryEquiv.neg ℝ (E := Vec k)) m

theorem even_power (τ : Test (Columns k))
    (hS : ∀ S T, τ.reject (-S,T) = τ.reject (S,T))
    (hT : ∀ S T, τ.reject (S,-T) = τ.reject (S,T))
    (u : Fin k → ℝ) (a b : ℝ) :
    (∫ p, τ.reject p ∂columnsLaw (|a| • u) (|b| • u)) =
      ∫ p, τ.reject p ∂columnsLaw (a • u) (b • u) := by
  have hs (m : Fin k → ℝ) :
      (∫ p, τ.reject p ∂columnsLaw (|a| • u) m) =
        ∫ p, τ.reject p ∂columnsLaw (a • u) m := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha,neg_smul,columnsLaw,← neg_shift,← Measure.map_id
      (μ := Conditional.gaussian m),Measure.map_prod_map _ _ measurable_neg measurable_id,
      integral_map (measurable_neg.prodMap measurable_id).aemeasurable
        τ.measurable.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p => hS p.1 p.2)
  rw [hs]
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb]
  rw [abs_of_nonpos hb,neg_smul,columnsLaw,← neg_shift,← Measure.map_id
    (μ := Conditional.gaussian (a • u)),Measure.map_prod_map _ _ measurable_id measurable_neg,
    integral_map (measurable_id.prodMap measurable_neg).aemeasurable
      τ.measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun p => hT p.1 p.2)

end CLRT.Favor
