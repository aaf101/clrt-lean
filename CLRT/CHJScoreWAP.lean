module

public import CLRT.CHJScoreBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CLRT.CHJ
open Inversion
variable {k : ℕ}

private def drift (δ R : ℝ) (p : ℝ × (Fin k → ℝ)) : Columns k :=
  ((R * (coefficient (prior δ) p.1).1) • p.2, (R * (coefficient (prior δ) p.1).2) • p.2)

private theorem drift_sq (δ R : ℝ) (p : ℝ × (Fin k → ℝ)) (hp : colSq p.2 = 1) :
    colSq (drift δ R p).1 + colSq (drift δ R p).2 = R^2 := by
  simp only [drift,colSq_smul,hp,mul_one,mul_pow,← mul_add,coefficient_unit]

private theorem drift_kernel (δ R : ℝ) (p : ℝ × (Fin k → ℝ)) (y : Columns k) :
    expPair (drift δ R p).1 (drift δ R p).2 y = Real.exp (R * exponent δ y p) := by
  simp only [drift,expPair,colDot,fitColumn,exponent,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem drift_moment (δ R : ℝ) (p : ℝ × (Fin k → ℝ)) (hp : colSq p.2 = 1) :
    (∫ y, expPair (drift δ R p).1 (drift δ R p).2 y ∂columnsLaw 0 0) =
      Real.exp (R^2/2) := by
  let one : Test (Columns k) := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := pair_tilt (drift δ R p).1 (drift δ R p).2 one
  simp only [one,one_mul,integral_const,probReal_univ,one_smul,drift_sq δ R p hp,
    Real.exp_neg,← div_eq_inv_mul] at he
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp he.symm

private theorem joint_integrable (j : Fin k) (δ R : ℝ) :
    Integrable (fun z : (ℝ × (Fin k → ℝ)) × Columns k =>
      Real.exp (R * exponent δ z.2 z.1)) ((mix k).prod (columnsLaw 0 0)) := by
  have hm : Continuous (fun z : (ℝ × (Fin k → ℝ)) × Columns k =>
      Real.exp (R * exponent δ z.2 z.1)) :=
    (continuous_const.mul ((exponent_joint k δ).comp continuous_swap)).rexp
  rw [integrable_prod_iff hm.measurable.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun p => ?_),?_⟩
  · simp_rw [← drift_kernel]
    exact pair_integrable _ _
  refine (integrable_const (Real.exp (R^2/2))).congr ?_
  filter_upwards [mix_unit j] with p hp
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  simp only [← drift_kernel,drift_moment δ R p hp]

/-- Appendix `sec:chjproof`. Integrability under the central law follows
from a Gaussian exponential moment common to every prior draw. -/
theorem score_integrable (j : Fin k) (δ R : ℝ) :
    Integrable (score (k := k) δ R) (columnsLaw 0 0) :=
  (joint_integrable j δ R).integral_prod_right

/-- Appendix `sec:chjproof`. The power at the sampled parameter is
integrable under the fixed-radius weights. -/
theorem power_integrable (δ R : ℝ) (ψ : Test (Columns k)) :
    Integrable (fun p : ℝ × (Fin k → ℝ) =>
      ∫ y, ψ.reject y ∂columnsLaw ((R * (coefficient (prior δ) p.1).1) • p.2)
        ((R * (coefficient (prior δ) p.1).2) • p.2)) (mix k) := by
  let v := fun p : ℝ × (Fin k → ℝ) =>
    ((R * (coefficient (prior δ) p.1).1,R * (coefficient (prior δ) p.1).2),p.2)
  have hv : Measurable v := by
    have h := (coefficient_continuous (prior δ)).measurable
    unfold v
    fun_prop
  have hm := (FirstOrder.missAt_meas ψ).comp hv
  have hi : Integrable (Function.uncurry (FirstOrder.missAt ψ) ∘ v) (mix k) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    have h := FirstOrder.missAt_mem ψ (v p).1 (v p).2
    change ‖FirstOrder.missAt ψ (v p).1 (v p).2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  apply ((integrable_const (1:ℝ)).sub hi).congr
  refine ae_of_all _ fun p => ?_
  exact sub_sub_cancel 1 _

/-- Appendix `sec:chjproof`. Express WAP as the expectation of power
on the common probability space for the coefficient and direction. -/
theorem wap_mix (δ R : ℝ) (ψ : Test (Columns k)) :
    WAP δ ψ R = ∫ p, (∫ y, ψ.reject y ∂columnsLaw
      ((R * (coefficient (prior δ) p.1).1) • p.2)
      ((R * (coefficient (prior δ) p.1).2) • p.2)) ∂mix k := by
  unfold WAP FirstOrder.fixedWAP mix
  rw [integral_prod _ (power_integrable δ R ψ),integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- Appendix `sec:chjproof`. The density of the mixture relative to the
central law is the score multiplied by exp(-R²/2). -/
theorem wap_eq (j : Fin k) (δ R : ℝ) (ψ : Test (Columns k)) :
    WAP δ ψ R = Real.exp (-(R^2/2)) *
      ∫ y, ψ.reject y * score δ R y ∂columnsLaw 0 0 := by
  let f := fun (p : ℝ × (Fin k → ℝ)) (y : Columns k) =>
    ψ.reject y * Real.exp (R * exponent δ y p)
  have hi : Integrable (Function.uncurry f) ((mix k).prod (columnsLaw 0 0)) := by
    let test : Test ((ℝ × (Fin k → ℝ)) × Columns k) :=
      ⟨ψ.reject ∘ Prod.snd,ψ.measurable.comp measurable_snd,fun z => ψ.bounds z.2⟩
    exact test.mul_integrable (joint_integrable j δ R)
  rw [wap_mix]
  trans ∫ p, Real.exp (-(R^2/2)) * (∫ y, f p y ∂columnsLaw 0 0) ∂mix k
  · apply integral_congr_ae
    filter_upwards [mix_unit j] with p hp
    change (∫ y, ψ.reject y ∂columnsLaw (drift δ R p).1 (drift δ R p).2) = _
    rw [pair_tilt,drift_sq δ R p hp]
    simp only [drift_kernel,f]
  rw [integral_const_mul,integral_integral_swap hi]
  simp only [f,score,integral_const_mul]

end CLRT.CHJ
