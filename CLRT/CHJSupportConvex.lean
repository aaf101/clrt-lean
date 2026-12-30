module

public import CLRT.CHJScoreBounds
public import CLRT.OracleProjection
import CLRT.PlugSizeTangent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict convexity of the conditional mixture in the whole first column in `sec:chjproof`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.CHJ
open Real

open ProbabilityTheory Inversion Conditional Calibration

variable {k n : ℕ} {δ R h q : ℝ}


theorem direction_dot_ne (j : Fin k) {v : Fin k → ℝ} (hv : v ≠ 0) :
    ∀ᵐ u ∂directions k, colDot u v ≠ 0 := by
  have h : NullSingletonClass (gaussianReal (colDot (direction v) 0) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have he : MeasurePreserving (colDot (direction v)) (gaussian 0)
      (gaussianReal (colDot (direction v) 0) 1) :=
    ⟨by unfold colDot;fun_prop,Oracle.projection_law _ (direction_unit hv) _⟩
  have hn : ∀ᵐ x ∂gaussianReal (colDot (direction v) 0) 1, x ≠ 0 := by
    rw [ae_iff]; simp
  rw [directions,ae_map_iff direction_measurable.aemeasurable]
  · filter_upwards [he.quasiMeasurePreserving.ae hn,norm_positive_ae j] with u hu hp
    have h₁ : colDot (direction v) u = (strength v)⁻¹ * colDot u v := by
      simp only [direction,strength,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have h₂ : colDot (direction u) v = (strength u)⁻¹ * colDot u v := by
      simp only [direction,strength,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [h₂]
    apply mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
    intro h₀
    exact hu (by rw [h₁,h₀,mul_zero])
  exact (measurableSet_eq_fun (show Measurable (fun x => colDot x v) by
    unfold colDot;fun_prop) (measurable_const (a:=0))).compl

theorem exponent_ne (j : Fin k) (δ : ℝ) (hR : 0 < R) {S T : Fin k → ℝ} (h : S ≠ T)
    (t : Fin k → ℝ) :
    ∀ᵐ p ∂mix k, R * exponent δ (S,t) p ≠ R * exponent δ (T,t) p := by
  have h₀ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hb : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (prior δ).β₀ := by rw [ae_iff]; simp
  unfold mix
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae (direction_dot_ne j (sub_ne_zero.mpr h))] with p hp hu
  have hc : (coefficient (prior δ) p.1).1 ≠ 0 :=
    div_ne_zero (((prior δ).identified_iff p.1 1).mpr ⟨one_ne_zero,hp⟩)
      (axisNorm_pos _ _).ne'
  rw [←sub_ne_zero,←mul_sub]
  apply mul_ne_zero hR.ne'
  convert mul_ne_zero hc hu using 1
  simp only [exponent,colDot,fitColumn,Pi.sub_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)


/-- Strict convexity with the second column held fixed, for every pair
of distinct first columns. The exceptional mixture directions have measure zero. -/
theorem score_strictConvex (j : Fin k) (δ : ℝ) (hR : 0 < R) (t : Fin k → ℝ) :
    StrictConvexOn ℝ univ (fun S => score δ R (S,t)) := by
  refine ⟨convex_univ,?_⟩
  intro S _ T _ h a b ha hb hab
  have hi := ((score_int j δ R (S,t)).const_mul a).add
    ((score_int j δ R (T,t)).const_mul b)
  dsimp only [score,smul_eq_mul]
  rw [←integral_const_mul,←integral_const_mul,
    ← integral_add ((score_int j δ R (S,t)).const_mul a)
      ((score_int j δ R (T,t)).const_mul b)]
  apply PlugSize.integral_strict (score_int j _ _ _) hi
  filter_upwards [exponent_ne j δ hR h t] with p hp
  have he : R * exponent δ (a • S + b • T,t) p =
      a • (R * exponent δ (S,t) p) + b • (R * exponent δ (T,t) p) := by
    simp only [exponent,colDot,fitColumn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show b = 1-a by linarith only [hab]]
    ring
  rw [he]
  exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hp ha hb hab

end CLRT.CHJ
