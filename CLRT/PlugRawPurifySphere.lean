module

public import CLRT.PlugAngleDefs
public import CLRT.PolarGaussian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.Plug
open ProbabilityTheory
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}

private theorem no_axis (n : ℕ) :
    ∀ᵐ X ∂gaussian (0 : Fin (n+2) → ℝ), (X 0)^2 ≠ colSq X := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hj : ∀ᵐ X ∂gaussian (0 : Fin (n+2) → ℝ), X (Fin.succ 0) ≠ 0 := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact Measure.pi_hyperplane (fun _ => gaussianReal 0 1) _ 0
  filter_upwards [hj] with X hX
  unfold colSq
  rw [Fin.sum_univ_succ]
  exact (lt_add_of_pos_right _ ((sq_pos_of_ne_zero hX).trans_le
    (Finset.single_le_sum (f := fun i : Fin (n+1) => X i.succ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)))).ne

private theorem no_cone (n : ℕ) (c : ℝ) :
    ∀ᵐ X ∂gaussian (0 : Fin (n+2) → ℝ), (X 0)^2 ≠ c * colSq X := by
  by_cases hc : c = 1
  · simpa only [hc,one_mul] using no_axis n
  let w (i : Fin (n+2)) := if i = 0 then (1:ℝ) else -c/(1-c)
  filter_upwards [Conditional.boundary_null w (by simp [w]) 0] with X hX
  have hn : 1-c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  intro he
  apply hX
  simp only [Conditional.quadratic,Function.eval,Fin.sum_univ_succ,w,
    Fin.succ_ne_zero,ite_false,ite_true,one_mul,← Finset.mul_sum]
  unfold colSq at he
  simp only [Fin.sum_univ_succ] at he
  field_simp
  linarith

/-- A prescribed squared coordinate of a uniform direction in at least
two dimensions cuts out a Gaussian-null cone. -/
theorem refLaw_atomless {N : ℕ} (hN : 2 ≤ N) : NullSingletonClass (refLaw N) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  constructor
  intro c
  have hm : Measurable (fun v : Fin (n+2) → ℝ => (v 0)^2) := by fun_prop
  rw [refLaw,directions,Measure.map_map hm direction_measurable,
    Measure.map_apply (hm.comp direction_measurable) (measurableSet_singleton c)]
  have he : ∀ᵐ X ∂gaussian (0 : Fin (n+2) → ℝ), (direction X 0)^2 ≠ c := by
    filter_upwards [norm_positive_ae (0 : Fin (n+2)),no_cone n c] with X hX h
    simp only [direction,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,sq_sqrt hX.le]
    exact fun e => h (by field_simp at e;linarith)
  simpa only [Set.preimage,Function.comp_apply,Set.mem_singleton_iff,not_ne_iff] using ae_iff.mp he

end CLRT.Plug



