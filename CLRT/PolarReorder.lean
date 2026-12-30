module

public import CLRT.PolarReorderWeight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CLRT.Polar
open Conditional (gaussian)
variable {k n : ℕ}

private theorem polar_weight (ψ : Test (Columns (n+1))) (T m : Fin (n+1) → ℝ) :
    let g := fun p => ψ.reject (compose p,T) * tilt m p
    Integrable g ((directions (n+1)).prod (chiSqLaw (n+1))) ∧
      (∫ S, ψ.reject (S,T) * cosh (colDot m S) ∂gaussian 0) =
        ∫ u, ∫ q, g (u,q) ∂chiSqLaw (n+1) ∂directions (n+1) := by
  intro g
  have hm : Measurable (fun S => ψ.reject (S,T)) :=
    ψ.measurable.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable (fun S => ψ.reject (S,T) * cosh (colDot m S)) :=
    hm.mul (by unfold colDot; fun_prop)
  have hi : Integrable g ((directions (n+1)).prod (chiSqLaw (n+1))) := by
    refine (tilt_integrable m).bdd_mul (c := 1)
      (hm.comp compose_measurable).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_eq_abs,abs_of_nonneg (ψ.bounds (compose p,T)).1]
    exact (ψ.bounds (compose p,T)).2
  refine ⟨hi,?_⟩
  rw [← integral_prod g hi,← gaussian_law (0:Fin (n+1)),
    integral_map_of_stronglyMeasurable compose_measurable hg.stronglyMeasurable]
  rfl

/-- `sec:angular`. Radial ordering weakly increases the rejection
probability at every mean of S, for each fixed T. -/
theorem ordered_conditional (ψ : Test (Columns (n+1)))
    (he : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T)) (m T : Fin (n+1) → ℝ) :
    (∫ S, ψ.reject (S,T) ∂gaussian m) ≤
      ∫ S, (ordered ψ).reject (S,T) ∂gaussian m := by
  obtain ⟨h₁,e₁⟩ := polar_weight ψ T m
  obtain ⟨h₂,e₂⟩ := polar_weight (ordered ψ) T m
  rw [paired ψ he,paired (ordered ψ) (ordered_evenS ψ he),e₁,e₂]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply integral_mono_ae h₁.integral_prod_left h₂.integral_prod_left
  filter_upwards [directions_unit (0:Fin (n+1)),(tilt_integrable m).prod_right_ae] with u hu hi
  exact ordered_weight ψ u T m hu hi

theorem ordered_power (ψ : Test (Columns (n+1)))
    (he : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T)) (m v : Fin (n+1) → ℝ) :
    (∫ p, ψ.reject p ∂columnsLaw m v) ≤
      ∫ p, (ordered ψ).reject p ∂columnsLaw m v := by
  have h₁ := ψ.integrable (columnsLaw m v)
  have h₂ := (ordered ψ).integrable (columnsLaw m v)
  unfold columnsLaw
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  exact integral_mono h₁.integral_prod_right h₂.integral_prod_right
    (ordered_conditional ψ he m)

/-- `sec:angular`. Replace an S-even randomized test by a deterministic
test that preserves conditional size and improves power weakly, including
at all rank-one alternatives. -/
theorem purify (n : ℕ) {α : ℝ} (ψ : Test (Columns (n+2)))
    (hs : CondSimilar α ψ) (he : ∀ S T, ψ.reject (-S,T) = ψ.reject (S,T)) :
    ∃ χ : Test (Columns (n+2)), χ.Binary ∧ CondSimilar α χ ∧
      ∀ m v : Fin (n+2) → ℝ, (∫ p, ψ.reject p ∂columnsLaw m v) ≤
        ∫ p, χ.reject p ∂columnsLaw m v :=
  ⟨ordered ψ,ordered_binary ψ,ordered_similar hs,ordered_power ψ he⟩

end CLRT.Polar

