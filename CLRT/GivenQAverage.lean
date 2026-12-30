module
public import CLRT.GivenQKernel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Integration over the T mean in the q comparison (`prop:conditional`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.GivenQ
open Conditional (gaussian)
open FirstOrder
variable {k n : ℕ} {α c q : ℝ}

variable {C : ℝ → ℝ} {ψ φ : Test (Columns k)}
def diff (ψ φ : Test (Columns k)) (p : Columns k) := ψ.reject p - φ.reject p

theorem diff_meas (ψ φ : Test (Columns k)) : Measurable (diff ψ φ) :=
  ψ.measurable.sub φ.measurable

theorem diff_bound (ψ φ : Test (Columns k)) (p : Columns k) : ‖diff ψ φ p‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le,diff]
  constructor <;> linarith [(ψ.bounds p).1,(φ.bounds p).1,(ψ.bounds p).2,(φ.bounds p).2]

def score (C : ℝ → ℝ) (p : Columns k) := form (C (colSq p.2)) p

theorem score_int (hm : Measurable C) (hp : ∀ q, 0 < C q) :
    Integrable (score C) (columnsLaw (0:Fin k → ℝ) 0) := by
  have h : Measurable (score (k:=k) C) := by unfold score form colSq colDot; fun_prop
  exact ((Oracle.colSq_integrable k).comp_fst (gaussian (0:Fin k → ℝ))).mono_nonneg h.aestronglyMeasurable
    (ae_of_all _ fun p => (form_mem (hp _) p).1) (ae_of_all _ fun p => (form_mem (hp _) p).2)

theorem weight_meas : Measurable (fun v : (Fin k → ℝ) × ℝ × ℝ =>
    weight v.1 v.2.1 v.2.2) := by unfold weight colSq; fun_prop

private theorem meas (hm : Measurable C) : Measurable (fun v : Columns k × (Fin k → ℝ) =>
      kernel (C (colSq v.1.2)) v.1 v.2) := by
    have hs : Measurable (fun v : Columns k × (Fin k → ℝ) =>
        (v.2,C (colSq v.1.2),colSq v.1.2)) := by unfold colSq; fun_prop
    refine (weight_meas.comp hs).mul ?_
    unfold colDot; fun_prop

private theorem joint_int (hm : Measurable C) (hp : ∀ q, 0 < C q) :
    Integrable (fun v : Columns k × (Fin k → ℝ) => kernel (C (colSq v.1.2)) v.1 v.2)
      ((columnsLaw 0 0).prod (gaussian 0)) := by
  have hg := meas (k:=k) hm
  refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun p : Columns k => kernel_int (hp (colSq p.2)) p,(score_int (k:=k) hm hp).congr ?_⟩
  filter_upwards with p
  change score C p = ∫ m, ‖kernel (C (colSq p.2)) p m‖ ∂gaussian 0
  refine (mixture (hp (colSq p.2)) p).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun m => (norm_of_nonneg
    (kernel_nonneg (hp (colSq p.2)) p m)).symm)

/-- Averaging the weighted curvature inequalities over m is legitimate
even when the cutoff is below one. Integrability is established in the
other order by the explicit mixture formula. -/
theorem average (ψ φ : Test (Columns k)) (hm : Measurable C) (hp : ∀ q, 0 < C q)
    (hh : ∀ m : Fin k → ℝ, 0 ≤ ∫ p, diff ψ φ p * kernel (C (colSq p.2)) p m ∂columnsLaw 0 0) :
    0 ≤ ∫ p, diff ψ φ p * score C p ∂columnsLaw 0 0 := by
  have hi := (joint_int (k:=k) hm hp).bdd_mul (c:=1)
    ((diff_meas ψ φ).comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p =>
      diff_bound ψ φ p.1)
  have ht : (∫ m, ∫ p, diff ψ φ p * kernel (C (colSq p.2)) p m ∂columnsLaw 0 0
      ∂gaussian 0) = ∫ p, diff ψ φ p * score C p ∂columnsLaw 0 0 := by
    refine (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans ?_)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change (∫ m, diff ψ φ p * kernel (C (colSq p.2)) p m ∂gaussian 0) = _
    rw [integral_const_mul,mixture (hp (colSq p.2))]
    rfl
  rw [← ht]
  exact integral_nonneg hh

theorem center (hψ : CondSimilar α ψ) (hφ : CondSimilar α φ)
    (hm : Measurable C) (hp : ∀ q, 0 < C q) {B : ℝ} (hb : ∀ q, C q ≤ B) :
    Integrable (fun p => diff ψ φ p * C (colSq p.2)) (columnsLaw 0 0) ∧
    (∫ p, diff ψ φ p * C (colSq p.2) ∂columnsLaw 0 0) = 0 := by
  have hi : Integrable (fun p => diff ψ φ p * C (colSq p.2)) (columnsLaw 0 0) := by
    have hg : Measurable (fun p : Columns k => C (colSq p.2)) := by unfold colSq; fun_prop
    refine Integrable.of_bound ((diff_meas ψ φ).mul hg).aestronglyMeasurable B ?_
    filter_upwards with p
    rw [norm_mul,norm_of_nonneg (hp _).le]
    exact (mul_le_of_le_one_left (hp _).le (diff_bound ψ φ p)).trans (hb _)
  refine ⟨hi,?_⟩
  have ht (τ : Test (Columns k)) (T : Fin k → ℝ) :
      Integrable (fun S => τ.reject (S,T)) (gaussian 0) := by
    have hm' := τ.measurable.comp (measurable_id.prodMk (measurable_const (a:=T)))
    refine Integrable.of_bound hm'.aestronglyMeasurable 1 ?_
    filter_upwards with S
    rw [norm_of_nonneg (τ.bounds (S,T)).1]
    exact (τ.bounds (S,T)).2
  unfold columnsLaw at hi ⊢
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hψ 0,hφ 0] with T h₁ h₂
  rw [integral_mul_const]
  unfold diff
  rw [integral_sub (ht ψ T) (ht φ T)]
  change (conditionalRejection ψ T-conditionalRejection φ T) * _ = _
  rw [h₁,h₂,sub_self,zero_mul]
  rfl
end CLRT.GivenQ
