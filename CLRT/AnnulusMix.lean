module
public import CLRT.Fisher
public import Mathlib.MeasureTheory.Group.Prod
import all CLRT.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Mixtures with respect to Lebesgue measure on the nuisance mean, Appendix F. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}

abbrev reference (k : ℕ) : Measure (Columns k) := (gaussian 0).prod volume

def average (K : Columns k → ℝ) (p : Columns k) : ℝ :=
  ∫ Z, K (p.1,p.2+Z) ∂gaussian 0

private theorem flip (k : ℕ) :
    MeasurePreserving (fun p : Columns k × (Fin k → ℝ) => ((p.1.1,p.1.2+p.2),-p.2))
      ((reference k).prod (gaussian 0)) ((reference k).prod (gaussian 0)) := by
  let μ := Conditional.gaussian (0:Fin k → ℝ)
  have hneg : MeasurePreserving Neg.neg μ μ :=
    ⟨measurable_neg, by simpa using neg_gaussian (0:Fin k → ℝ)⟩
  have ha := measurePreserving_prodAssoc μ (volume : Measure (Fin k → ℝ)) μ
  have hf := ((MeasurePreserving.id (volume : Measure (Fin k → ℝ))).prod hneg).comp
    (measurePreserving_add_prod volume μ)
  exact (MeasurePreserving.symm _ ha).comp (((MeasurePreserving.id μ).prod hf).comp ha)

variable {K h : Columns k → ℝ}

private theorem joint_int (hi : Integrable K (reference k))
    (hm : Measurable h) (hb : ∀ p, |h p| ≤ 1) :
    Integrable (fun p : Columns k × (Fin k → ℝ) => K p.1 * h (p.1.1,p.1.2+p.2))
      ((reference k).prod (gaussian 0)) := by
  have h₁ := hi.comp_fst (gaussian (0:Fin k → ℝ))
  apply h₁.norm.mono' (h₁.aestronglyMeasurable.mul (by apply Measurable.aestronglyMeasurable; fun_prop))
  apply ae_of_all
  intro p
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (h _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb _)

private theorem fold_average (hi : Integrable K (reference k))
    (hm : Measurable h) (hb : ∀ p, |h p| ≤ 1) :
    Integrable (fun p => h p * average K p) (reference k) ∧
    (∫ p, h p * average K p ∂reference k) =
      ∫ p, K p * average h p ∂reference k := by
  let F := fun p : Columns k × (Fin k → ℝ) => K p.1 * h (p.1.1,p.1.2+p.2)
  let H := fun p : Columns k × (Fin k → ℝ) => ((p.1.1,p.1.2+p.2),-p.2)
  let ν := (reference k).prod (gaussian (0:Fin k → ℝ))
  have ht : MeasurePreserving H ν ν := flip k
  have hf : Integrable F ν := joint_int hi hm hb
  have hg := ht.integrable_comp_of_integrable hf
  have e : (∫ p, (F ∘ H) p ∂ν) = ∫ p, F p ∂ν :=
    (integral_map ht.measurable.aemeasurable (ht.map_eq.symm ▸ hf.aestronglyMeasurable :
      AEStronglyMeasurable F (ν.map H))).symm.trans (by rw [ht.map_eq])
  have g (p : Columns k) : (∫ Z, (F ∘ H) (p,Z) ∂gaussian 0) = h p * average K p := by
    simp only [F,H,Function.comp_apply,add_neg_cancel_right,Prod.mk.eta,average,
      integral_mul_const,mul_comm (h _)]
  constructor
  · simpa only [g] using hg.integral_prod_left
  · rw [integral_prod _ hg,integral_prod _ hf] at e
    simpa only [g,F,average,integral_const_mul] using e

/-- Appendix F, `sec:rapid`. Lebesgue mixing over v = bu, rewritten with
T fixed and V = T+Z. The weight and the condition on gains may depend on v. -/
theorem mix_identity (hi : Integrable K (reference k))
    (hm : Measurable h) (hb : ∀ p, |h p| ≤ 1)
    (hK : ∀ v, Integrable (fun S => K (S,v)) (gaussian 0)) :
    Integrable (fun p => h p * average K p) (reference k) ∧
    (∫ p, h p * average K p ∂reference k) =
      ∫ v, ∫ p, h p * K (p.1,v) ∂columnsLaw 0 v := by
  obtain ⟨hi',he⟩ := fold_average hi hm hb
  have ht : Integrable (fun p => K p * average h p) (reference k) := by
    have hj := (joint_int hi hm hb).integral_prod_left
    simpa only [average,integral_const_mul] using hj
  refine ⟨hi',he.trans ?_⟩
  rw [integral_prod_symm _ ht]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hk := (hK v).comp_fst (gaussian v)
  have hw : Integrable (fun p : Columns k => h p * K (p.1,v)) (columnsLaw 0 v) := by
    refine hk.norm.mono' (hm.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
    refine ae_of_all _ fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb p)
  dsimp only
  rw [columnsLaw,integral_prod _ hw]
  refine integral_congr_ae (ae_of_all _ fun S => ?_)
  dsimp only
  rw [integral_mul_const,mul_comm,average,← shifted_gaussian v,integral_map
    (by fun_prop : Measurable (fun T => v+T)).aemeasurable
    ((by fun_prop : Measurable (fun T => h (S,T))).aestronglyMeasurable)]

end CLRT.Annulus
