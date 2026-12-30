module
public import CLRT.PosteriorTurn

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Differentiation under rotations for Lipschitz spherical priors (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

def weight (b : ℝ) (n u : Fin k → ℝ) := exp (b * colDot n u)

def q (b : ℝ) (n : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :=
  (f u)^2 * weight b n u

def derivative (f : (Fin k → ℝ) → ℝ) (n e u : Fin k → ℝ) :=
  fderiv ℝ (lift f) (toLp 2 u) (tangent n e u)

def score (b : ℝ) (n e : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :=
  2 * f u * derivative f n e u * weight b n u - b * colDot e u * q b n f u

theorem derivative_meas (f : (Fin k → ℝ) → ℝ) (n e : Fin k → ℝ) :
    Measurable (derivative f n e) := by
  have hm := (measurable_fderiv ℝ (lift f)).comp (WithLp.measurable_toLp 2 (Fin k → ℝ))
  have ht : Measurable (tangent n e) := by unfold tangent colDot; fun_prop
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk ht)

theorem derivative_bound (h : Plane n e) (hu : colSq u = 1) (f : (Fin k → ℝ) → ℝ) :
    |derivative f n e u| ≤ gradient f u := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (lift f) (toLp 2 u)).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h.norm_tangent hu))

theorem weight_le (hn : colSq n = 1) (hu : colSq u = 1) (b : ℝ) : weight b n u ≤ exp |b| :=
  exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (dot_abs hn hu)))

theorem Plane.diff (h : Plane n e) (hu : colSq u = 1)
    (hf : DifferentiableAt ℝ (lift f) (toLp 2 u)) (b : ℝ) :
    HasDerivAt (fun s => q b n f (turn n e s u)) (score b n e f u) 0 := by
  have h₁ : HasDerivAt (fun s => f (turn n e s u)) (derivative f n e u) 0 := by
    have hd := turn_deriv n e u
    have he (s : ℝ) : f (turn n e s u) = lift f (toLp 2 (turn n e s u)) := by
      rw [lift,NormedSpace.normalize_eq_self_of_norm_eq_one
        (unit_vec ((h.turn_sq s u).trans hu))]
    have hh : HasFDerivAt (lift f) (fderiv ℝ (lift f) (toLp 2 u))
        (toLp 2 (turn n e 0 u)) := by rw [turn_zero]; exact hf.hasFDerivAt
    simp_rw [he]
    exact hh.comp_hasDerivAt 0 hd
  have h₂ := (((Real.hasDerivAt_cos 0).mul_const (colDot n u)).sub
    ((Real.hasDerivAt_sin 0).mul_const (colDot e u))).const_mul b
  have hd := (h₁.pow 2).mul h₂.exp
  simp only [Pi.sub_apply,Pi.pow_apply,turn_zero,cos_zero,sin_zero,zero_mul,one_mul,neg_zero,zero_sub,sub_zero,
    Nat.cast_ofNat] at hd
  simp only [q,weight,h.dot,score]
  convert hd using 1
  ring

private theorem exp_change {x y z : ℝ} (hx : x ≤ z) (hy : y ≤ z) :
    |exp x - exp y| ≤ exp z * |x-y| := by
  have hh (a b : ℝ) (h : a ≤ z) : exp a - exp b ≤ exp z * |a-b| := by
    have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at hp
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (exp_pos a).le]
  exact abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [hh y x hy],hh x y hx⟩

theorem Plane.weight_change (h : Plane n e) (hu : colSq u = 1) (s t b : ℝ) :
    |weight b n (turn n e s u)-weight b n (turn n e t u)| ≤
      exp |b| * (|b| * (2*|s-t|)) := by
  have hh (r : ℝ) := exp_le_exp.mp (weight_le h.axis ((h.turn_sq r u).trans hu) b)
  apply (exp_change (hh s) (hh t)).trans
  rw [← mul_sub,abs_mul,h.dot,h.dot]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show (cos s*colDot n u-sin s*colDot e u)-(cos t*colDot n u-sin t*colDot e u) =
    (cos s-cos t)*colDot n u + (sin t-sin s)*colDot e u by ring,two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm (sin t)]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (dot_abs h.axis hu)).trans
    (abs_cos_sub_cos_le _ _)) ((mul_le_of_le_one_right (abs_nonneg _) (dot_abs h.unit hu)).trans
      (abs_sin_sub_sin_le _ _))

theorem Plane.uniform_lip (h : Plane n e) (hl : Lip f A) (j : Fin k) (b : ℝ) :
    ∃ M : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 →
      LipschitzOnWith (Real.nnabs M) (fun s => q b n f (turn n e s u)) univ := by
  obtain ⟨D,hD⟩ := hl.bounded j
  have hn : 0 ≤ D := (hD _ h.axis).1.trans (hD _ h.axis).2
  let M := (A:ℝ)*4*(D+D)*exp |b|+D^2*exp |b| *|b| *2
  refine ⟨M,fun u hu => lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro s _ t _
  let x := turn n e s u
  let y := turn n e t u
  have hx : colSq x = 1 := (h.turn_sq s u).trans hu
  have hy : colSq y = 1 := (h.turn_sq t u).trans hu
  have hc : |f x-f y| ≤ (A:ℝ)*(4*|s-t|) := by
    rw [←Real.norm_eq_abs]
    exact (lipschitzOnWith_iff_norm_sub_le.mp hl (x:=toLp 2 x) (unit_vec hx)
      (y:=toLp 2 y) (unit_vec hy)).trans (mul_le_mul_of_nonneg_left (h.change hu s t) A.coe_nonneg)
  have hf : |f x ^ 2 - f y ^ 2| ≤ (A:ℝ)*(4*|s-t|)*(D+D) := by
    rw [sq_sub_sq,mul_comm,abs_mul]
    exact mul_le_mul hc ((abs_add_le _ _).trans (add_le_add (hD _ hx).2 (hD _ hy).2))
      (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,coe_nnabs,abs_of_nonneg (show 0 ≤ M by unfold M; positivity)]
  change |q b n f x - q b n f y| ≤ _
  rw [q,q,show f x ^ 2 * weight b n x - f y ^ 2 * weight b n y =
    (f x ^ 2-f y ^ 2)*weight b n x + f y ^ 2*(weight b n x - weight b n y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < weight b n x from exp_pos _),abs_pow]
  apply (add_le_add (mul_le_mul hf (weight_le h.axis hx b) (exp_pos _).le (by positivity))
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hD _ hy).2 2)
      (h.weight_change hu s t b) (abs_nonneg _) (sq_nonneg _))).trans_eq
  unfold M; ring

end CLRT.Fisher.Posterior
