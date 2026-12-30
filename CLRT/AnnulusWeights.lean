module
public import CLRT.AnnulusMix
public import CLRT.AnnulusExpandDamped
public import CLRT.CriticalZeroEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The two radial likelihood weights of Appendix F, `sec:rapid`. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Metric

structure RadialWeight (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  bound : ∃ C : ℝ, ∀ x, 0 ≤ x → f x ≤ C
  support : ∃ R : ℝ, ∀ x, R < x → f x = 0

variable {f : ℝ → ℝ}

def tilted (a : ℝ) (f : ℝ → ℝ) (p : Columns k) : ℝ :=
  f (strength p.2) * Scalar.ratio a (colDot (direction p.2) p.1)

def quadratic (f : ℝ → ℝ) (p : Columns k) : ℝ :=
  f (strength p.2) * (colDot p.2 p.1 ^ 2 - colSq p.2)

private theorem radial_int (k : ℕ) (hf : RadialWeight f) (m : ℕ) :
    Integrable (fun v : Fin k → ℝ => f (strength v) * strength v ^ m) := by
  obtain ⟨R,hR⟩ := hf.support
  obtain ⟨C,hC⟩ := hf.bound
  have hi : Integrable ((closedBall (0:Fin k → ℝ) R).indicator (fun _ => C * R^m)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  apply hi.mono' (by
    have hm := hf.meas
    apply Measurable.aestronglyMeasurable
    unfold strength colSq; fun_prop)
  refine ae_of_all _ fun v => ?_
  have hs : 0 ≤ strength v := sqrt_nonneg _
  by_cases hr : strength v ≤ R
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 ((sup_norm_le_sqrt v).trans hr)),
      Real.norm_of_nonneg (mul_nonneg (hf.nonneg _ hs) (pow_nonneg hs _))]
    exact mul_le_mul (hC _ hs) (pow_le_pow_left₀ hs hr m)
      (pow_nonneg hs _) ((hf.nonneg _ hs).trans (hC _ hs))
  · rw [hR _ (not_le.mp hr),zero_mul,norm_zero]
    exact indicator_nonneg (fun v hv =>
      mul_nonneg ((hf.nonneg 0 le_rfl).trans (hC 0 le_rfl))
        (pow_nonneg ((norm_nonneg v).trans (mem_closedBall_zero_iff.mp hv)) m)) v

private theorem ratio_majorant (a : ℝ) (u S : Fin k → ℝ) :
    ‖Scalar.ratio a (colDot (direction u) S)‖ ≤ exp (a^2) * exp (colSq S/4) := by
  have hd : colSq (direction u) ≤ 1 := by
    by_cases h : u = 0
    · simp [direction,h,colSq]
    exact (direction_unit h).le
  have hx : colDot (direction u) S ^ 2 ≤ colSq S :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (direction u) S).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd)
  let x := colDot (direction u) S
  have h : |a*x| ≤ a^2 + colSq S/4 := by
    rw [abs_le]
    constructor <;> nlinarith [show x^2 ≤ colSq S from hx,sq_nonneg (2*a+x),sq_nonneg (2*a-x)]
  rw [Scalar.ratio,Real.norm_of_nonneg (mul_pos (exp_pos _) (cosh_pos _)).le,
    ←exp_add]
  apply (mul_le_of_le_one_left (cosh_pos _).le (exp_le_one_iff.mpr (by nlinarith))).trans
  rw [cosh_eq]
  linarith [exp_le_exp.2 (abs_le.1 h).2,exp_le_exp.2
    (neg_le.2 (abs_le.1 h).1)]

private theorem dominated {K : Columns k → ℝ} (hm : Measurable K) {L U : (Fin k → ℝ) → ℝ}
    (hl : Integrable L (gaussian 0)) (hu : Integrable U)
    (hb : ∀ S v, ‖K (S,v)‖ ≤ L S * U v) :
    Integrable K (reference k) ∧ ∀ v, Integrable (fun S => K (S,v)) (gaussian 0) :=
  ⟨(hl.mul_prod hu).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => hb p.1 p.2),
    fun v => (hl.mul_const (U v)).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun S => hb S v)⟩

theorem tilted_int (k : ℕ) (a : ℝ) (hf : RadialWeight f) :
    Integrable (tilted a f) (reference k) ∧ ∀ v : Fin k → ℝ,
      Integrable (fun S => tilted a f (S,v)) (gaussian 0) := by
  have hm : Measurable (tilted (k := k) a f) := by
    have := hf.meas
    unfold tilted Scalar.ratio direction strength colDot colSq; fun_prop
  apply dominated hm ((Fisher.noise_exp k).const_mul (exp (a^2))) (radial_int k hf 0)
  intro S v
  dsimp only [tilted]
  rw [pow_zero,mul_one,norm_mul,Real.norm_of_nonneg (hf.nonneg (strength v) (sqrt_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (ratio_majorant a v S) (hf.nonneg (strength v) (sqrt_nonneg _))

theorem quadratic_int (k : ℕ) (hf : RadialWeight f) :
    Integrable (quadratic f) (reference k) ∧ ∀ v : Fin k → ℝ,
      Integrable (fun S => quadratic f (S,v)) (gaussian 0) := by
  have hm : Measurable (quadratic (k := k) f) := by
    have := hf.meas
    unfold quadratic strength colDot colSq; fun_prop
  apply dominated hm ((Oracle.colSq_integrable k).add (integrable_const 1)) (radial_int k hf 2)
  intro S v
  have h : colDot v S ^ 2 ≤ colSq v * colSq S :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v S
  have hv : 0 ≤ colSq v := by rw [← strength_sq]; positivity
  have hp := hf.nonneg (strength v) (sqrt_nonneg _)
  dsimp only [quadratic,Pi.add_apply]
  rw [norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs,strength_sq,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (colDot v S)]

end CLRT.Annulus
