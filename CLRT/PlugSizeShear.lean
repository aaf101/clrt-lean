module

public import CLRT.PlugSizeRadial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eliminating the residual shear for null events in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

theorem ae_prod_reverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {H : X × Y → Prop}
    (hH : MeasurableSet {p | H p}) :
    (∀ᵐ p ∂μ.prod ν, H p) ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, H (x,y) := by
  rw [← Measure.prod_swap,ae_map_iff measurable_swap.aemeasurable hH]
  exact Measure.ae_prod_iff_ae_ae (measurable_swap hH)

private theorem ae_shear (v y : Fin k → ℝ) (H : (Fin k → ℝ) → Prop)
    (hH : MeasurableSet {x | H x}) :
    (∀ᵐ T ∂gaussian v, H (T-y)) ↔ ∀ᵐ T ∂gaussian 0, H T := by
  have he : (gaussian v).map (fun T => T-y) = gaussian (v-y) := by
    rw [← shifted_gaussian v, Measure.map_map (by fun_prop) (by fun_prop),
      ← shifted_gaussian (v-y)]
    exact congrArg (fun g => (gaussian 0).map g) (funext fun T => by
      simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm])
  rw [← ae_map_iff (f:=fun T => T-y) (by fun_prop) hH,he]
  exact ⟨fun h => (gaussian_ac _ _).ae_le h,fun h => (gaussian_ac _ _).ae_le h⟩

/-- Null sets for the fitted pair conditional on the residuals. The
shear may be discarded by equivalence of shifted Gaussians, after
which the first column can be written in independent polar coordinates. -/
theorem plugin_ae_iff (v : Fin (n+1) → ℝ) (r : Columns m)
    (H : Columns (n+1) → Prop) (hH : MeasurableSet {p | H p}) :
    (∀ᵐ p ∂columnsLaw 0 v, H (plugin (p,r))) ↔
      ∀ᵐ T ∂gaussian (0:Fin (n+1) → ℝ),
      ∀ᵐ u ∂directions (n+1), ∀ᵐ d ∂chiSqLaw (n+1),
        H ((firstSD r)⁻¹ • (√d • u),(secondSD r)⁻¹ • T) := by
  have hm : MeasurableSet {p : Columns (n+1) | H (plugin (p,r))} :=
    ((plugin_measurable _ _).comp (measurable_id.prodMk measurable_const)) hH
  let A := fun p : Columns (n+1) => ((firstSD r)⁻¹ • p.1,(secondSD r)⁻¹ • p.2)
  have hA : Measurable A := by unfold A;fun_prop
  have ha : MeasurableSet {p | H (A p)} := hA hH
  refine Iff.trans ?_ (Iff.trans (ae_prod_reverse (μ:=gaussian 0) (ν:=gaussian 0) ha) ?_)
  · rw [columnsLaw,Measure.ae_prod_iff_ae_ae hm,Measure.ae_prod_iff_ae_ae ha]
    apply eventually_congr
    refine ae_of_all _ fun S => ?_
    exact ae_shear v (coef r • S) (fun y => H (A (S,y)))
      ((hA.comp (measurable_const.prodMk measurable_id)) hH)
  · apply eventually_congr
    refine ae_of_all _ fun T => ?_
    have h : MeasurableSet {S | H (A (S,T))} :=
      (hA.comp (measurable_id.prodMk measurable_const)) hH
    rw [← Polar.gaussian_law (0:Fin (n+1)), ae_map_iff Polar.compose_measurable.aemeasurable h]
    exact Measure.ae_prod_iff_ae_ae (Polar.compose_measurable h)

end CLRT.PlugSize
