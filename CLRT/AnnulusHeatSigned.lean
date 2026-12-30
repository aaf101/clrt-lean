module
public import CLRT.AnnulusHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Signed profile identities before removing the negative part (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
variable {f g : ℝ → ℝ} {t : ℝ}

theorem heat_integrable (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    Integrable (fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z))) (gaussian 0) := by
  obtain ⟨C,hC⟩ := hf.bound
  have hm := hf.meas
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold strength colSq shifted; fun_prop)
    C (ae_of_all _ fun Z => ?_)
  have hv : 0 ≤ strength (shifted t Z) := sqrt_nonneg _
  rw [Real.norm_of_nonneg (hf.nonneg _ hv)]
  exact hC _ hv

theorem signed_heat (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g) :
    heat n (f-g) = heat n f - heat n g ∧
    deriv (heat n (f-g)) = deriv (heat n f) - deriv (heat n g) ∧
    deriv (deriv (heat n (f-g))) = deriv (deriv (heat n f)) - deriv (deriv (heat n g)) := by
  have h : heat n (f-g) = heat n f - heat n g := funext fun t =>
    integral_sub (heat_integrable n hf t) (heat_integrable n hg t)
  have hd : deriv (heat n (f-g)) = deriv (heat n f) - deriv (heat n g) := by
    rw [h]
    exact funext fun t => deriv_sub (heat_analytic n hf t).differentiableAt
      (heat_analytic n hg t).differentiableAt
  refine ⟨h,hd,?_⟩
  rw [hd]
  exact funext fun t => deriv_sub (heat_analytic n hf t).deriv.differentiableAt
    (heat_analytic n hg t).deriv.differentiableAt

theorem heat_parallel_sub (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g) (ht : 0 < t) :
    let H := heat n (f-g)
    let F := fun Z : Fin (n+2) → ℝ => (f-g) (strength (shifted t Z)) * (shifted t Z 0)^2
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = (t^2+1)*H t + 2*t*deriv H t + deriv (deriv H) t := by
  obtain ⟨hi,he⟩ := heat_parallel n hf ht
  obtain ⟨hj,hd⟩ := heat_parallel n hg ht
  obtain ⟨h,h₁,h₂⟩ := signed_heat n hf hg
  dsimp only [Pi.sub_apply]
  simp only [sub_mul]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hd,h₂,h₁,h]
  simp only [Pi.sub_apply]
  ring

theorem heat_perp_sub (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g) (ht : 0 < t) :
    let H := heat n (f-g)
    let F := fun Z : Fin (n+2) → ℝ => (f-g) (strength (shifted t Z)) * (shifted t Z 1)^2
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = H t + deriv H t / t := by
  obtain ⟨hi,he⟩ := heat_perp n hf ht
  obtain ⟨hj,hd⟩ := heat_perp n hg ht
  obtain ⟨h,h₁,h₂⟩ := signed_heat n hf hg
  dsimp only [Pi.sub_apply]
  simp only [sub_mul]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hd,h₁,h]
  simp only [Pi.sub_apply]
  ring

end CLRT.Annulus
