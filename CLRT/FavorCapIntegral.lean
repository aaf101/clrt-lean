module

public import CLRT.FavorCapCompare
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular moments and cap mass for the tangent field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

variable {n k : ℕ} {x y t a b d w h : ℝ}

open DirectionUpper

variable {B τ : ℝ} {u v : Fin (n+2) → ℝ}

theorem P_meas (n : ℕ) (t : ℝ) :
    Measurable (fun v : Fin (n+2) → ℝ => P n t (v 0)) :=
  (P_measurable n).comp (measurable_const.prodMk (measurable_pi_apply _))

theorem P_integrable (n : ℕ) (ht : 2 ≤ t) :
    Integrable (fun v => P n t (v 0)) (directions (n+2)) := by
  refine Integrable.of_bound (P_meas n t).aestronglyMeasurable 2 ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  have h := P_mem n ht (first_mem hv)
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2

theorem tilt_weighted (n : ℕ) {u : Fin (n+2) → ℝ} (hτ : 0 < τ) (ht : 2 ≤ t)
    (hB : t^2 ≤ 2*B) (hu : colSq u = 1) :
    let f := fun v => tilt u (τ*B) v * P n t (v 0)
    Integrable f (directions (n+2)) ∧
      (∫ v, f v ∂directions (n+2)) ≤
        (8*(2+48/τ)^3*P n t (u 0)) * (∫ v, tilt u (τ/2*B) v ∂directions (n+2)) := by
  intro f
  have h₀ : 0 ≤ B := by nlinarith
  have hm : Measurable f :=
    (measurable_const.mul (gap_meas u)).exp.mul (P_meas n t)
  have hi := (tilt_int 0 hu (show 0 ≤ τ/2*B by positivity)).const_mul
    (8*(2+48/τ)^3*P n t (u 0))
  have hj : Integrable f (directions (n+2)) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [directions_unit (0:Fin (n+2))] with v hv
    rw [Real.norm_of_nonneg (show 0 ≤ f v from
      mul_nonneg (Real.exp_pos _).le (P_mem n ht (first_mem hv)).1.le)]
    exact P_tilt n hτ ht hB hu hv
  refine ⟨hj,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hj hi ((directions_unit (0:Fin (n+2))).mono
    (fun _ hv => P_tilt n hτ ht hB hu hv))

theorem cap_weighted (n : ℕ) {u : Fin (n+2) → ℝ} (ht : 2 ≤ t)
    (hB : t^2 ≤ 2*B) (hu : colSq u = 1) :
    let f := fun v => if B*(1-colDot v u) ≤ 1 then P n t (v 0) else 0
    Integrable f (directions (n+2)) ∧
      (directions (n+2)).real (cap u (1/B)) * (P n t (u 0)/5832) ≤
        ∫ v, f v ∂directions (n+2) := by
  intro f
  have h₀ : 0 < B := by nlinarith
  have he : f = (cap u (1/B)).indicator (fun v => P n t (v 0)) := by
    ext v
    simp only [f,Set.indicator,cap,Set.mem_ofPred_eq,gap,le_div_iff₀' h₀]
  rw [he,integral_indicator (cap_meas _ _)]
  have hi := P_integrable n ht
  refine ⟨hi.indicator (cap_meas _ _),?_⟩
  rw [← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrableOn_const (measure_ne_top _ _)) hi.integrableOn ?_
  filter_upwards [ae_restrict_of_ae (directions_unit (0:Fin (n+2))),
    ae_restrict_mem (cap_meas u (1/B))] with v hv hm
  exact P_cap n ht hB hu hv ((le_div_iff₀' h₀).mp hm)

end CLRT.Favor
