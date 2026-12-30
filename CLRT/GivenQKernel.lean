module
public import CLRT.RateClasses
public import CLRT.GivenQMoment
import all CLRT.ChiScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Recovering the conditional acceptance ellipsoid by averaging local shifts (`prop:conditional`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.GivenQ
open Conditional (gaussian)
open FirstOrder
variable {k n : ℕ} {α c q : ℝ}

def weight (m : Fin k → ℝ) (c q : ℝ) :=
  ((√c)^k * exp ((1-c)*colSq m/2)) * (c^2/(max 0 q+c)*exp (-(max 0 q/c)/2))

def form (c : ℝ) (p : Columns k) :=
  (c * colSq p.1 + colDot p.1 p.2 ^ 2) / (colSq p.2 + c)

theorem nonneg (v : Fin k → ℝ) : 0 ≤ colSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_mem (m : Fin k → ℝ) {C : ℝ} (hc : 0 < c) (hu : c ≤ C) (q : ℝ) :
    weight m c q ∈ Icc 0 ((√C)^k * exp (colSq m/2) * C) := by
  have hm := nonneg m
  have hp := hc.trans_le hu
  have hq : 0 ≤ max 0 q := le_max_left _ _
  have h₁ : exp ((1-c)*colSq m/2) ≤ exp (colSq m/2) :=
    exp_le_exp.mpr (by nlinarith)
  have h₂ : c^2/(max 0 q+c) ≤ C := by
    refine le_trans ?_ hu
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₃ : exp (-(max 0 q/c)/2) ≤ 1 := exp_le_one_iff.mpr (by
    have hp := div_nonneg hq hc.le
    linarith)
  unfold weight
  refine ⟨by positivity,?_⟩
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hu) _)
    h₁ (exp_pos _).le (by positivity))
      ((mul_le_of_le_one_right (by positivity) h₃).trans h₂) (by positivity) (by positivity)

theorem form_mem (hc : 0 < c) (p : Columns k) : form c p ∈ Icc 0 (colSq p.1) := by
  have hx := nonneg p.1
  have hq := nonneg p.2
  have hz : colDot p.1 p.2 ^ 2 ≤ colSq p.1 * colSq p.2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.1 p.2
  unfold form
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem scale (f : (Fin k → ℝ) → ℝ) (hc : 0 < c) :
    (∫ m, f m ∂gaussian 0) =
      ∫ m, ((√c)^k * exp ((1-c)*colSq m/2)) * f (√c • m) ∂gaussian 0 := by
  simpa only [sq_sqrt hc.le] using ChiScaling.scaled f (sqrt_pos.mpr hc)

private theorem dot_scale (x y : Fin k → ℝ) (a b : ℝ) :
    colDot (a • x) (b • y) = a*b*colDot x y := by
  simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dot_shift (T m S : Fin k → ℝ) (hc : 0 < c) :
    (√c)⁻¹ * colDot ((√c)⁻¹ • T + m) S =
      colDot S T / c + (√c)⁻¹ * colDot m S := by
  have he : colDot ((√c)⁻¹ • T + m) S =
      (√c)⁻¹ * colDot S T + colDot m S := by
    simp only [colDot,Pi.smul_apply,Pi.add_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
      Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,mul_add,← mul_assoc,← sq,inv_pow,sq_sqrt hc.le,inv_mul_eq_div]

private theorem shifted_moment (T S : Fin k → ℝ) (hc : 0 < c) :
    (∫ m, ((√c)⁻¹ * colDot m S)^2 ∂gaussian ((√c)⁻¹ • T)) =
      (colDot S T / c)^2 + c⁻¹ * colSq S := by
  have hf : Measurable (fun m => ((√c)⁻¹ * colDot m S)^2) := by unfold colDot; fun_prop
  rw [← shifted_gaussian,integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp_rw [fun m => dot_shift T m S hc]
  rw [moment,inv_pow,sq_sqrt hc.le]

def kernel (c : ℝ) (p : Columns k) (m : Fin k → ℝ) :=
  weight m c (colSq p.2) * (exp (colDot m p.2) * colDot m p.1 ^ 2)

theorem kernel_nonneg (hc : 0 < c) (p : Columns k) (m : Fin k → ℝ) :
    0 ≤ kernel c p m :=
  mul_nonneg (weight_mem m hc le_rfl _).1 (mul_nonneg (exp_pos _).le (sq_nonneg _))

/-- Appendix to `prop:conditional`. Mixing null T means against a
q-dependent positive weight recovers the exact CLRT quadratic form. -/
theorem mixture (hc : 0 < c) (p : Columns k) :
    (∫ m, kernel c p m ∂gaussian 0) = form c p := by
  let f (m : Fin k → ℝ) := ((√c)⁻¹ * colDot m p.1)^2
  have h : Measurable f := by unfold f colDot; fun_prop
  have ht := column_tilt ((√c)⁻¹ • p.2) h
  have hm : (∫ m, f m ∂gaussian ((√c)⁻¹ • p.2)) =
      (colDot p.1 p.2 / c)^2 + c⁻¹ * colSq p.1 := shifted_moment _ _ hc
  rw [hm,colSq_smul,inv_pow,sq_sqrt hc.le,inv_mul_eq_div _ (colSq p.2),
    scale (fun m => f m * exp (colDot ((√c)⁻¹ • p.2) m)) hc] at ht
  have hs : form c p = (c^2/(colSq p.2+c))*((colDot p.1 p.2 / c)^2 + c⁻¹ * colSq p.1) := by
    have hp : 0 < colSq p.2+c := add_pos_of_nonneg_of_pos (nonneg _) hc
    unfold form
    field_simp
    ring
  rw [hs,ht,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  have he : colDot ((√c)⁻¹ • p.2) (√c • m) = colDot m p.2 := by
    rw [dot_scale,inv_mul_cancel₀ (sqrt_pos.mpr hc).ne',one_mul]
    simp [colDot,mul_comm]
  have hs' : f (√c • m) = colDot m p.1 ^ 2 := by
    have hi := dot_scale m p.1 (√c) 1
    rw [one_smul,mul_one] at hi
    unfold f
    rw [hi,inv_mul_cancel_left₀ (sqrt_pos.mpr hc).ne']
  dsimp only
  rw [kernel,weight,max_eq_right (nonneg _),hs',he]
  ring

theorem kernel_int (hc : 0 < c) (p : Columns k) :
    Integrable (kernel c p) (gaussian 0) := by
  by_cases h : p.1 = 0
  · have he : kernel c p = fun _ => 0 := by ext; simp [kernel,colDot,h]
    rw [he]; exact integrable_zero _ _ _
  have hp : 0 < colSq p.1 := lt_of_le_of_ne (nonneg _) (Ne.symm (mt (colSq_eq_zero _).mp h))
  have ht := nonneg p.2
  have hs : 0 < form c p := by unfold form; positivity
  by_contra hn
  rw [← mixture hc,integral_undef hn] at hs
  exact lt_irrefl _ hs
end CLRT.GivenQ
