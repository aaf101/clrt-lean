module

public import CLRT.CHJScoreDef
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CLRT.CHJ
open Inversion
variable {k : ℕ}

/-- Appendix `sec:chjproof`. The prior concentrates on unit directions. -/
theorem mix_unit (j : Fin k) : ∀ᵐ p ∂mix k, colSq p.2 = 1 :=
  Measure.quasiMeasurePreserving_snd.ae (directions_unit j)

/-- Appendix `sec:chjproof`. The exponent is jointly continuous in data
and parameters. -/
theorem exponent_joint (k : ℕ) (δ : ℝ) :
    Continuous (Function.uncurry (exponent (k := k) δ)) := by
  have h := coefficient_continuous (prior δ)
  unfold Function.uncurry exponent colDot fitColumn
  fun_prop

/-- Appendix `sec:chjproof`. The parameter map is continuous at fixed data. -/
theorem exponent_continuous (δ : ℝ) (y : Columns k) : Continuous (exponent δ y) :=
  (exponent_joint k δ).comp (continuous_const.prodMk continuous_id)

/-- Appendix `sec:chjproof`. The larger Gram eigenvalue bounds every
squared normalized exponent, uniformly in the prior direction. -/
theorem exponent_bound (δ : ℝ) (y : Columns k) (p : ℝ × (Fin k → ℝ)) (hp : colSq p.2 = 1) :
    |exponent δ y p| ≤ limitScore y := by
  let v := coefficient (prior δ) p.1
  have hh : (exponent δ y p)^2 ≤ colSq p.2 * colSq (fitColumn y.1 y.2 v.1 v.2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.2 (fitColumn y.1 y.2 v.1 v.2)
  rw [hp,one_mul] at hh
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact hh.trans ((fitted_sum_max y.1 y.2).2 ⟨v.1,v.2,coefficient_unit _ _,rfl⟩)

/-- Appendix `sec:chjproof`. At fixed data the unnormalized likelihood
is bounded almost surely under the mixing measure. -/
theorem score_int (j : Fin k) (δ R : ℝ) (y : Columns k) :
    Integrable (fun p => Real.exp (R * exponent δ y p)) (mix k) := by
  have hm : Continuous (fun p => Real.exp (R * exponent δ y p)) :=
    (continuous_const.mul (exponent_continuous δ y)).rexp
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable (Real.exp (|R| * limitScore y))
  filter_upwards [mix_unit j] with p hp
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (exponent_bound δ y p hp) (abs_nonneg R))

/-- Appendix `sec:chjproof`. The score is positive at every data pair. -/
theorem score_pos (j : Fin k) (δ R : ℝ) (y : Columns k) : 0 < score δ R y := by
  rw [score,integral_pos_iff_support_of_nonneg
    (fun _ => (Real.exp_pos _).le) (score_int j δ R y)]
  simp [Function.support,Real.exp_ne_zero]

/-- Appendix `sec:chjproof`. Uniform upper bound for the Laplace limit. -/
theorem score_le (j : Fin k) (δ R : ℝ) (y : Columns k) (hR : 0 ≤ R) :
    score δ R y ≤ Real.exp (R * limitScore y) := by
  suffices score δ R y ≤ ∫ _p, Real.exp (R * limitScore y) ∂mix k by simpa using this
  apply integral_mono_ae (score_int j δ R y) (integrable_const _)
  filter_upwards [mix_unit j] with p hp
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (exponent_bound δ y p hp)) hR)

/-- Appendix `sec:chjproof`. Joint measurability permits integration
over the independent coefficient and direction. -/
theorem score_measurable (k : ℕ) (δ R : ℝ) : Measurable (score (k := k) δ R) := by
  have h : Continuous (fun z : Columns k × (ℝ × (Fin k → ℝ)) =>
      Real.exp (R * exponent δ z.1 z.2)) :=
    (continuous_const.mul (exponent_joint k δ)).rexp
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Appendix `sec:chjproof`. The scaled log score is measurable. -/
theorem logScore_measurable (k : ℕ) (δ R : ℝ) : Measurable (logScore (k := k) δ R) :=
  (score_measurable k δ R).log.div_const _

end CLRT.CHJ
