module
public import CLRT.AnnulusHeatMGF
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Diagonal entries of the weighted Gaussian second moment in Appendix F.3. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
variable {f : ℝ → ℝ} {t : ℝ}

private theorem longitudinal (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    response (0 : Fin (n+2)) f t = fun s => exp (s*t+s^2/2)*heat n f (t+s) := by
  funext s
  have e : (Pi.single 0 t + Pi.single 0 s : Fin (n+2) → ℝ) = Pi.single 0 (t+s) := by
    ext i; simp [Pi.single_apply]; split <;> simp
  simpa using response_eq (0 : Fin (n+2)) hf t s (t+s) (by
    rw [e]; simp [colSq,Pi.single_apply,ite_pow])

theorem heat_analytic (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    AnalyticAt ℝ (heat n f) t := by
  have he : heat n f = fun s => response (0 : Fin (n+2)) f 0 s / exp (s^2/2) := by
    funext s
    rw [longitudinal n hf]
    simp [(exp_pos _).ne']
  rw [he]
  exact (response_analytic _ hf _ _).div ((analyticAt_id.pow 2).div_const.rexp) (exp_pos _).ne'

private theorem first (n : ℕ) (hf : RadialWeight f) (t : ℝ) :
    let H := heat n f
    deriv (response (0 : Fin (n+2)) f t) = fun s =>
      exp (s*t+s^2/2)*((t+s)*H (t+s) + deriv H (t+s)) := by
  intro H
  funext s
  have h := hasDerivAt_id' s
  have hg := (heat_analytic n hf (t+s)).differentiableAt.hasDerivAt.comp s (h.const_add t)
  have he := ((h.mul_const t).add ((h.pow 2).div_const 2)).exp
  have hd := (he.mul hg).deriv
  simp only [Pi.mul_def,Pi.add_def,Pi.pow_def,Function.comp_def] at hd
  rw [longitudinal n hf,hd]
  unfold H
  ring

/-- Appendix F.3, `sec:rapid`. The parallel second moment, including the
translation of both the linear and quadratic terms. -/
theorem heat_parallel (n : ℕ) (hf : RadialWeight f) (_ht : 0 < t) :
    let H := heat n f
    let g := fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z)) * (shifted t Z 0)^2
    Integrable g (gaussian 0) ∧ (∫ Z, g Z ∂gaussian 0) =
      (t^2+1)*H t + 2*t*deriv H t + deriv (deriv H) t := by
  intro H g
  obtain ⟨hi,he⟩ := response_second (0 : Fin (n+2)) hf t
  refine ⟨hi,he.trans ?_⟩
  have h := hasDerivAt_id' (0:ℝ)
  have ha := h.const_add t
  have hh := heat_analytic n hf (t+0)
  have h₁ := hh.differentiableAt.hasDerivAt.comp 0 ha
  have h₂ := hh.deriv.differentiableAt.hasDerivAt.comp 0 ha
  have hx := ((h.mul_const t).add ((h.pow 2).div_const 2)).exp
  have hd := (hx.mul ((ha.mul h₁).add h₂)).deriv
  simp only [Pi.mul_def,Pi.add_def,Pi.pow_def,Function.comp_def] at hd
  rw [first n hf t]
  rw [hd]
  unfold H
  simp
  ring

private def R (t s : ℝ) := √(t^2+s^2)

private theorem r_der (ht : 0 < t) (s : ℝ) :
    HasDerivAt (R t) (s / R t s) s := by
  have hr : 0 < t^2+s^2 := by positivity
  have h := (((hasDerivAt_id' s).pow 2).const_add (t^2)).sqrt hr.ne'
  unfold R
  convert h using 1
  simp
  field_simp

private theorem transverse (n : ℕ) (hf : RadialWeight f) (ht : 0 < t) :
    let H := heat n f
    deriv (response (1 : Fin (n+2)) f t) = fun s =>
      exp (s^2/2)*(s*H (R t s) + deriv H (R t s)*(s/R t s)) := by
  intro H
  have he : response (1 : Fin (n+2)) f t = fun s => exp (s^2/2)*H (R t s) := by
    funext s
    have hr : colSq (plane n t s) = R t s ^ 2 := (plane_sq ..).trans
      (sq_sqrt (by positivity)).symm
    simpa using response_eq 1 hf t s _ hr
  funext s
  have hh := (heat_analytic n hf _).differentiableAt.hasDerivAt.comp s (r_der ht s)
  have hx := (((hasDerivAt_id' s).pow 2).div_const 2).exp
  have hd := (hx.mul hh).deriv
  simp only [Pi.mul_def,Pi.pow_def,Function.comp_def] at hd
  rw [he]
  unfold H
  rw [hd]
  ring

/-- Appendix F.3, `sec:rapid`. A perpendicular shift s replaces t by
√(t²+s²). Its first derivative vanishes at zero and its second is 1/t. -/
theorem heat_perp (n : ℕ) (hf : RadialWeight f) (ht : 0 < t) :
    let H := heat n f
    let g := fun Z : Fin (n+2) → ℝ => f (strength (shifted t Z)) * (shifted t Z 1)^2
    Integrable g (gaussian 0) ∧ (∫ Z, g Z ∂gaussian 0) = H t + deriv H t / t := by
  intro H g
  obtain ⟨hi,he⟩ := response_second (1 : Fin (n+2)) hf t
  refine ⟨hi,he.trans ?_⟩
  have h := hasDerivAt_id' (0:ℝ)
  have hr : R t 0 = t := by simp [R,sqrt_sq ht.le]
  have hd := r_der ht 0
  have hh := heat_analytic n hf (R t 0)
  have h₁ := hh.differentiableAt.hasDerivAt.comp 0 hd
  have h₂ := hh.deriv.differentiableAt.hasDerivAt.comp 0 hd
  have hx := ((h.pow 2).div_const 2).exp
  have hq := h.div hd (hr.trans_ne ht.ne')
  have h' := (hx.mul ((h.mul h₁).add (h₂.mul hq))).deriv
  simp only [Pi.mul_def,Pi.div_def,Pi.add_def,Pi.pow_def,Function.comp_def] at h'
  rw [transverse n hf ht]
  unfold H
  rw [h']
  simp [hr]
  field_simp

end CLRT.Annulus
