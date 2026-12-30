module
public import CLRT.AnnulusHeatSigned
import all CLRT.AnnulusHeatMGF
import all CLRT.AnnulusHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The two Gaussian score formulas for signed profiles in `sec:rapid`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open ProbabilityTheory
variable {f g : ℝ → ℝ} {t : ℝ}

private theorem first_value (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    let F := fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z)) * shifted t Z 0
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = t * heat n f t + deriv (heat n f) t := by
  intro F
  have h := domain (0 : Fin (n+2)) hf t 0
  have he := deriv_mgf_zero h
  rw [law_mean hf] at he
  change deriv (response (0 : Fin (n+2)) f t) 0 = ∫ Z, F Z ∂gaussian 0 at he
  rw [first n hf t] at he
  refine ⟨(law_int hf t _).1 ?_,by simpa using he.symm⟩
  simpa using integrable_pow_of_mem_interior_integrableExpSet h 1

private theorem centered (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    let F := fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z)) * Z 0
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = deriv (heat n f) t := by
  intro F
  obtain ⟨hi,he⟩ := first_value n hf t
  have hj := (heat_integrable n hf t).const_mul t
  have e (Z : Fin (n+2) → ℝ) : F Z = f (strength (shifted t Z)) * shifted t Z 0 -
      t * f (strength (shifted t Z)) := by
    unfold F; rw [show shifted t Z 0 = t+Z 0 by simp [shifted]]; ring
  simp_rw [funext e]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,integral_const_mul,←heat,add_sub_cancel_left]

private theorem centered₂ (n : ℕ) (hf : RadialWeight f) (ht : 0 < t) :
    let F := fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z)) * (Z 0 ^ 2 - 1)
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = deriv (deriv (heat n f)) t := by
  intro F
  obtain ⟨hi,he⟩ := heat_parallel n hf ht
  obtain ⟨hj,hz⟩ := centered n hf t
  have h₁ := (heat_integrable n hf t).const_mul (t^2+1)
  have h₂ := hj.const_mul (2*t)
  have e (Z : Fin (n+2) → ℝ) : F Z = f (strength (shifted t Z)) * shifted t Z 0 ^ 2 -
      ((t^2+1)* f (strength (shifted t Z)) + 2*t*(f (strength (shifted t Z))*Z 0)) := by
    unfold F; rw [show shifted t Z 0 = t+Z 0 by simp [shifted]]; ring
  rw [funext e]
  refine ⟨hi.sub (h₁.add h₂),?_⟩
  dsimp only
  have hh : Integrable (fun x : Fin (n+2) → ℝ =>
      (t^2+1)*f (strength (shifted t x)) + 2*t*(f (strength (shifted t x))*x 0)) (gaussian 0) :=
    h₁.add h₂
  rw [integral_sub hi hh,integral_add h₁ h₂,he,integral_const_mul,integral_const_mul,
    hz,←heat,add_sub_cancel_left]

theorem heat_deriv_sub (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g) (_ht : 0 < t) :
    let H := heat n (f-g)
    let F := fun Z : Fin (n+2) → ℝ => (f-g) (strength (shifted t Z)) * Z 0
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = deriv H t := by
  obtain ⟨hi,he⟩ := centered n hf t
  obtain ⟨hj,hd⟩ := centered n hg t
  have hh := (signed_heat n hf hg).2.1
  dsimp only [Pi.sub_apply]
  simp only [sub_mul]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hd,hh]
  rfl


theorem heat_deriv2_sub (n : ℕ) (hf : RadialWeight f) (hg : RadialWeight g) (ht : 0 < t) :
    let H := heat n (f-g)
    let F := fun Z : Fin (n+2) → ℝ => (f-g) (strength (shifted t Z)) * (Z 0^2-1)
    Integrable F (gaussian 0) ∧ (∫ Z, F Z ∂gaussian 0) = deriv (deriv H) t := by
  obtain ⟨hi,he⟩ := centered₂ n hf ht
  obtain ⟨hj,hd⟩ := centered₂ n hg ht
  have hh := (signed_heat n hf hg).2.2
  dsimp only [Pi.sub_apply]
  simp only [sub_mul]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hd,hh]
  rfl

end CLRT.Annulus
