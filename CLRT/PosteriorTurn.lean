module
public import CLRT.EnergyCriterion
public import CLRT.FavorDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Rotation identity for the tangent component in Appendix G (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

structure Plane (n e : Fin k → ℝ) : Prop where
  axis : colSq n = 1
  unit : colSq e = 1
  perp : colDot n e = 0

theorem dot_flip (x y : Fin k → ℝ) : colDot x y = colDot y x := by
  simp [colDot,mul_comm]

theorem dot_add (x y z : Fin k → ℝ) (r : ℝ) :
    colDot z (x + r • y) = colDot z x + r * colDot z y := by
  simp only [colDot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm r]

theorem dot_self (x : Fin k → ℝ) : colDot x x = colSq x := by simp [colDot,colSq,sq]


private theorem add_axis (x : Fin k → ℝ) (h : colSq u = 1) (r : ℝ) :
    colSq (x+r • u) = colSq x + 2*r*colDot u x + r^2 := by
  rw [← dot_self,dot_add,dot_flip,dot_add,dot_self,dot_flip x u,dot_flip (x+r • u),
    dot_add,dot_self,h]
  ring

def turn (n e : Fin k → ℝ) (s : ℝ) (u : Fin k → ℝ) :=
  u + ((cos s-1)*colDot n u - sin s * colDot e u) • n +
    ((cos s-1)*colDot e u + sin s * colDot n u) • e

theorem Plane.turn_sq (h : Plane n e) (s : ℝ) (u : Fin k → ℝ) :
    colSq (turn n e s u) = colSq u := by
  rw [turn,add_axis _ h.unit,add_axis _ h.axis,dot_add,dot_flip e n,h.perp]
  linear_combination ((colDot n u)^2+(colDot e u)^2) * sin_sq_add_cos_sq s

theorem Plane.law (h : Plane n e) (s : ℝ) :
    (directions k).map (turn n e s) = directions k := by
  let L : Vec k →ₗᵢ[ℝ] Vec k :=
    { toFun := fun x => toLp 2 (turn n e s x.ofLp)
      map_add' := by
        intro x y
        have ha (z : Fin k → ℝ) :
            colDot z (x+y).ofLp = colDot z x.ofLp + colDot z y.ofLp := by
          simp [colDot,mul_add,Finset.sum_add_distrib]
        ext i
        simp only [turn,ha,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,smul_eq_mul]
        ring
      map_smul' := by
        intro a x
        have ha (z : Fin k → ℝ) : colDot z (a • x).ofLp = a*colDot z x.ofLp := by
          simp [colDot,Finset.mul_sum,mul_left_comm a]
        ext i
        simp only [turn,ha,Pi.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring
      norm_map' := by
        intro x
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          ((norm_sq_col _).trans ((h.turn_sq s x.ofLp).trans (norm_sq_col x.ofLp).symm)) }
  exact directions_rotate (L.toLinearIsometryEquiv rfl)

def tangent (n e u : Fin k → ℝ) : Vec k :=
  (-colDot e u) • toLp 2 n + (colDot n u) • toLp 2 e

theorem turn_zero (n e u : Fin k → ℝ) : turn n e 0 u = u := by simp [turn]

theorem Plane.dot (h : Plane n e) (s : ℝ) (u : Fin k → ℝ) :
    colDot n (turn n e s u) = cos s * colDot n u - sin s * colDot e u := by
  rw [turn,dot_add,dot_add,h.perp,dot_self,h.axis]; ring

theorem turn_deriv (n e u : Fin k → ℝ) :
    HasDerivAt (fun s => (toLp 2 (turn n e s u) : Vec k)) (tangent n e u) 0 := by
  have hc := (Real.hasDerivAt_cos 0).sub_const 1
  have hs := Real.hasDerivAt_sin 0
  have h₁ := ((hc.mul_const (colDot n u)).sub (hs.mul_const (colDot e u))).smul_const
    (toLp 2 n : Vec k)
  have h₂ := ((hc.mul_const (colDot e u)).add (hs.mul_const (colDot n u))).smul_const
    (toLp 2 e : Vec k)
  have hh := (h₁.const_add (toLp 2 u : Vec k)).add h₂
  simp only [sin_zero,cos_zero,neg_zero,zero_mul,one_mul,zero_sub,zero_add] at hh
  exact hh

theorem Plane.norm_tangent (h : Plane n e) (hu : colSq u = 1) : ‖tangent n e u‖ ≤ 1 := by
  have hp : 0 ≤ colSq (u+(-colDot n u) • n+(-colDot e u) • e) := by unfold colSq; positivity
  rw [add_axis _ h.unit,add_axis _ h.axis,hu,dot_add,dot_flip e n,h.perp] at hp
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖(toLp 2 ((-colDot e u) • n+(colDot n u) • e) : Vec k)‖^2 ≤ _
  have he : colDot e ((-colDot e u) • n) = 0 := by
    have hh := dot_add 0 n e (-colDot e u)
    rw [zero_add,dot_flip e n,h.perp,mul_zero,add_zero] at hh
    rw [hh]; simp [colDot]
  rw [norm_sq_col,add_axis _ h.unit,he,colSq_smul,h.axis]
  linarith

theorem dot_abs (hn : colSq n = 1) (hu : colSq u = 1) : |colDot n u| ≤ 1 := by
  have he : 0 ≤ colSq (u+(-colDot n u) • n) := by unfold colSq; positivity
  rw [add_axis _ hn,hu] at he
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private theorem diff_trig {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (s t : ℝ) :
    |((cos s-1)*x + sin s*y) - ((cos t-1)*x + sin t*y)| ≤ 2*|s-t| := by
  rw [show ((cos s-1)*x+sin s*y) - ((cos t-1)*x+sin t*y) =
    (cos s-cos t)*x+(sin s-sin t)*y by ring,two_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_cos_sub_cos_le _ _))
    ((mul_le_of_le_one_right (abs_nonneg _) hy).trans (abs_sin_sub_sin_le _ _))

theorem Plane.change (h : Plane n e) (hu : colSq u = 1) (s t : ℝ) :
    ‖(toLp 2 (turn n e s u) : Vec k) - toLp 2 (turn n e t u)‖ ≤ 4 * |s-t| := by
  let X := fun r => (cos r-1)*colDot n u - sin r*colDot e u
  let Y := fun r => (cos r-1)*colDot e u + sin r*colDot n u
  have h₁ := dot_abs h.axis hu
  have h₂ := dot_abs h.unit hu
  have hX : |X s-X t| ≤ 2*|s-t| := by
    simpa only [X,mul_neg,sub_eq_add_neg] using diff_trig h₁ ((abs_neg _).trans_le h₂) s t
  have hY : |Y s-Y t| ≤ 2*|s-t| := diff_trig h₂ h₁ s t
  have he : (toLp 2 (turn n e s u) : Vec k) - toLp 2 (turn n e t u) =
      (X s-X t) • toLp 2 n + (Y s-Y t) • toLp 2 e := by
    change ((toLp 2 u + X s • toLp 2 n) + Y s • toLp 2 e) -
      ((toLp 2 u + X t • toLp 2 n) + Y t • toLp 2 e) = _
    rw [sub_smul (X s) (X t),sub_smul (Y s) (Y t)]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,unit_vec h.axis,unit_vec h.unit,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

end CLRT.Fisher.Posterior
