module
public import CLRT.AnnulusReflection
import all CLRT.AnnulusOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Gaussian translations for the two diagonal Hessian entries in Appendix F.3. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open ProbabilityTheory
variable {f : ℝ → ℝ} {t : ℝ}

def heat (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ Z : Fin (n+2) → ℝ, f (strength (shifted t Z)) ∂gaussian 0

def density (n : ℕ) (f : ℝ → ℝ) (t : ℝ) (Z : Fin (n+2) → ℝ) :=
  f (strength (shifted t Z))

def weightedLaw (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : Measure (Fin (n+2) → ℝ) :=
  (gaussian 0).withDensity (fun Z => ENNReal.ofReal (density n f t Z))

def response (i : Fin (n+2)) (f : ℝ → ℝ) (t : ℝ) :=
  mgf (fun Z => shifted t Z i) (weightedLaw n f t)

private theorem dens_meas (hf : RadialWeight f) (n : ℕ) (t : ℝ) :
    Measurable (density n f t) := by
  have := hf.meas
  unfold density strength shifted colSq; fun_prop

private theorem law_int (hf : RadialWeight f) (t : ℝ) (g : (Fin (n+2) → ℝ) → ℝ) :
    Integrable g (weightedLaw n f t) ↔
      Integrable (fun Z => density n f t Z * g Z) (gaussian 0) := by
  have h (Z) : 0 ≤ density n f t Z := hf.nonneg _ (sqrt_nonneg _)
  rw [weightedLaw,integrable_withDensity_iff (dens_meas hf n t).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h _),mul_comm]

private theorem law_mean (hf : RadialWeight f) (t : ℝ) (g : (Fin (n+2) → ℝ) → ℝ) :
    (∫ Z, g Z ∂weightedLaw n f t) = ∫ Z, density n f t Z * g Z ∂gaussian 0 := by
  have h (Z) : 0 ≤ density n f t Z := hf.nonneg _ (sqrt_nonneg _)
  rw [weightedLaw,integral_withDensity_eq_integral_toReal_smul (dens_meas hf n t).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h _),smul_eq_mul]

private theorem domain (i : Fin (n+2)) (hf : RadialWeight f) (t s : ℝ) :
    s ∈ interior (integrableExpSet (fun Z => shifted t Z i) (weightedLaw n f t)) := by
  rw [show integrableExpSet (fun Z => shifted t Z i) (weightedLaw n f t) = univ from ?_,
    interior_univ]
  · exact mem_univ _
  apply eq_univ_of_forall
  intro a
  refine (law_int hf t (fun Z => exp (a * shifted t Z i))).2 ?_
  have he : Integrable (fun Z : Fin (n+2) → ℝ => exp (a*Z i)) (gaussian 0) := by
    simpa [colDot,Pi.single_apply,ite_mul] using integrable_exp_dot (Pi.single i a)
  obtain ⟨C,hC⟩ := hf.bound
  simp only [shifted,Pi.add_apply,mul_add,exp_add]
  refine (he.const_mul _).bdd_mul (dens_meas hf n t).aestronglyMeasurable
    (c := C) (ae_of_all _ fun Z => ?_)
  have h : 0 ≤ density n f t Z := hf.nonneg _ (sqrt_nonneg _)
  rw [Real.norm_of_nonneg h]
  exact hC _ (sqrt_nonneg _)

theorem response_analytic (i : Fin (n+2)) (hf : RadialWeight f) (t s : ℝ) :
    AnalyticAt ℝ (response i f t) s :=
  analyticAt_mgf (domain i hf t s)

theorem response_second (i : Fin (n+2)) (hf : RadialWeight f) (t : ℝ) :
    let g := fun Z => f (strength (shifted t Z)) * shifted t Z i ^ 2
    Integrable g (gaussian 0) ∧ (∫ Z, g Z ∂gaussian 0) = deriv (deriv (response i f t)) 0 := by
  intro g
  have hd := domain i hf t 0
  have he := iteratedDeriv_mgf_zero hd 2
  rw [law_mean hf,iteratedDeriv_succ,iteratedDeriv_one] at he
  exact ⟨(law_int hf t _).1 (integrable_pow_of_mem_interior_integrableExpSet hd 2),he.symm⟩

private theorem heat_radial (hf : RadialWeight f) (V : Fin (n+2) → ℝ)
    (r : ℝ) (hr : colSq V = r^2) :
    (∫ Z, f (strength (V+Z)) ∂gaussian 0) = heat n f r := by
  obtain ⟨G,hG⟩ := rotate_exists V (Pi.single 0 r)
    (by rw [hr]; simp [colSq,Pi.single_apply,ite_pow])
  have hm : Measurable (fun Z : Fin (n+2) → ℝ => f (strength (Pi.single 0 r+Z))) := by
    have := hf.meas
    unfold strength colSq; fun_prop
  have he := integral_map_of_stronglyMeasurable (μ := gaussian 0)
    (rotate_measurable G) hm.stronglyMeasurable
  rw [rotate_gaussian] at he
  change _ = ∫ Z : Fin (n+2) → ℝ, f (strength (Pi.single 0 r + Z)) ∂gaussian 0
  rw [he]
  simp only [←hG,←rotate_add,strength,rotate_sq]

theorem response_eq (i : Fin (n+2)) (hf : RadialWeight f) (t s r : ℝ)
    (hr : colSq (Pi.single 0 t + Pi.single i s) = r^2) :
    response i f t s = exp (s * (Pi.single 0 t : Fin (n+2) → ℝ) i + s^2/2) * heat n f r := by
  have hd := dens_meas hf n t
  have h := column_tilt (Pi.single i s) hd
  rw [←shifted_gaussian (Pi.single i s),
    integral_map (by fun_prop : Measurable (fun Z : Fin (n+2) → ℝ => (Pi.single i s : Fin (n+2) → ℝ) + Z)).aemeasurable
      hd.aestronglyMeasurable] at h
  have h₁ : (∫ Z, density n f t (Pi.single i s + Z) ∂gaussian 0) = heat n f r := by
    simp only [density,shifted,←add_assoc]
    exact heat_radial hf _ _ hr
  have he (Z : Fin (n+2) → ℝ) : colDot (Pi.single i s) Z = s*Z i := by
    simp [colDot,Pi.single_apply,ite_mul]
  have hs : colSq (Pi.single i s) = s^2 := by simp [colSq,Pi.single_apply,ite_pow]
  simp only [h₁,he,hs] at h
  rw [response,mgf,law_mean hf, h,exp_add,neg_div,exp_neg]
  simp only [shifted,Pi.add_apply,mul_add,exp_add,
    mul_left_comm (density _ _ _ _) (exp _) _,integral_const_mul]
  field_simp

end CLRT.Annulus
