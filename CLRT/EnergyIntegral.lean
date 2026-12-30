module
public import CLRT.EnergyLaw
public import CLRT.Fisher

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Integrating the gradient along all reflected chords (`eq:fisher`). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Energy
open Conditional (gaussian)
open Window
variable {k n : ℕ} {f : (Fin k → ℝ) → ℝ} {A : ℝ≥0}
  {α a b s : ℝ} {u v : Fin k → ℝ}

theorem along_ae (hf : Lip f A) (j : Fin k) (b : ℝ) :
    ∀ᵐ p ∂joint k b, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      DifferentiableAt ℝ (lift f) (toLp 2 (inside s p)) := by
  have hm : MeasurableSet {p : Columns k × ℝ |
      DifferentiableAt ℝ (lift f) (toLp 2 (inside p.2 p.1))} :=
    ((WithLp.measurable_toLp _ _).comp (inside_meas k)) (measurableSet_of_differentiableAt ℝ (lift f))
  apply (Measure.ae_ae_comm (p:=fun p s => DifferentiableAt ℝ (lift f)
    (toLp 2 (inside s p))) hm).mpr
  filter_upwards with s
  exact (independent j b s).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (hf.differentiable j))

private theorem noiseLaw (k : ℕ) (b : ℝ) :
    Integrable (fun r : ℝ => exp (r/4)) (law k b) ∧
    (∫ r, exp (r/4) ∂law k b) = noiseMoment k := by
  have hm : Measurable (fun r : ℝ => exp (r/4)) := by fun_prop
  have he : law k b = (gaussian (0:Fin k → ℝ)).map colSq := by
    rw [law,joint,Measure.map_map (radius_meas _ _) (move_meas _ _)]
    have heq : (radius (k:=k) b) ∘ move b = colSq ∘ Prod.snd := by
      ext p; simp [move,radius]
    rw [heq,← Measure.map_map (by unfold colSq; fun_prop) measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul]
  rw [he,integrable_map_measure hm.aestronglyMeasurable
    (show Measurable (colSq (ι:=Fin k)) by unfold colSq; fun_prop).aemeasurable,
    integral_map_of_stronglyMeasurable (by unfold colSq; fun_prop) hm.stronglyMeasurable]
  exact ⟨noise_exp k,rfl⟩

def avgEnergy (f : (Fin k → ℝ) → ℝ) := ∫ u, gradient f u^2 ∂directions k

def price (b : ℝ) (f : (Fin k → ℝ) → ℝ) (s : ℝ) (p : Columns k) :=
  exp (radius b p/4) * gradient f (inside s p)^2

private theorem one_step (hf : Lip f A) (j : Fin k) (b s : ℝ) :
    Integrable (price b f s) (joint k b) ∧
    (∫ p, price b f s p ∂joint k b) = noiseMoment k * avgEnergy f := by
  let g := fun p : ℝ × (Fin k → ℝ) => exp (p.1/4) * gradient f p.2^2
  have hi : Integrable g ((law k b).prod (directions k)) :=
    (noiseLaw k b).1.mul_prod (weight_int j (gradient_meas f)
      (fun _ hu => ⟨norm_nonneg _,hf.bound hu⟩))
  have hm : Measurable g :=
    (show Measurable (fun p : ℝ × (Fin k → ℝ) => exp (p.1/4)) by fun_prop).mul
      (((gradient_meas f).comp measurable_snd).pow_const 2)
  have hl := independent j b s
  refine ⟨hl.integrable_comp_of_integrable hi,?_⟩
  change (∫ p, g (radius b p,inside s p) ∂joint k b) = _
  rw [← integral_map_of_stronglyMeasurable hl.measurable hm.stronglyMeasurable,hl.map_eq]
  rw [integral_prod _ hi]
  simp only [g,integral_const_mul,integral_mul_const,(noiseLaw k b).2,avgEnergy]

def charge (b : ℝ) (f : (Fin k → ℝ) → ℝ) (p : Columns k) :=
  exp (radius b p/4) * ∫ s in Ioc (0:ℝ) 1, gradient f (inside s p)^2

theorem charge_int (hf : Lip f A) (j : Fin k) (b : ℝ) :
    Integrable (charge b f) (joint k b) ∧
    (∫ p, charge b f p ∂joint k b) = noiseMoment k * avgEnergy f := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hm : Measurable (Function.uncurry (price b f)) :=
    (((radius_meas k b).comp measurable_snd).div_const 4).exp.mul
      (((gradient_meas f).comp ((inside_meas k).comp measurable_swap)).pow_const 2)
  have he (s : ℝ) : (∫ p, ‖price b f s p‖ ∂joint k b) = noiseMoment k * avgEnergy f := by
    refine Eq.trans (integral_congr_ae ?_) (one_step hf j b s).2
    exact ae_of_all _ fun p => Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hi : Integrable (Function.uncurry (price b f)) (μ.prod (joint k b)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => (one_step hf j b s).1,?_⟩
    simp only [Function.uncurry_apply_pair,he]
    exact integrable_const _
  have hh (p : Columns k) : (∫ s, price b f s p ∂μ) = charge b f p := integral_const_mul _ _
  have h₁ := hi.integral_prod_right
  have h₂ := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,hh] at h₁
  simp only [hh,(one_step hf j b _).2] at h₂
  exact ⟨h₁,by simpa [μ] using h₂.symm⟩

end CLRT.Fisher.Energy
