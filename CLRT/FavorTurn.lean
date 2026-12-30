module

public import CLRT.FavorDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Plane rotations for the spherical integration by parts in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real WithLp

variable {n : ℕ} {i : Fin (n+2)} {v u : Fin (n+2) → ℝ}


def turn (i : Fin (n+2)) (t : ℝ) (v : Fin (n+2) → ℝ) (j : Fin (n+2)) :=
  if j = 0 then cos t * v 0 + sin t * v i
  else if j = i then cos t * v i - sin t * v 0
  else v j

theorem turn_sq (hi : i ≠ 0) (t : ℝ) (v : Fin (n+2) → ℝ) :
    colSq (turn i t v) = colSq v := by
  have he (j) : turn i t v j ^ 2 - v j ^ 2 =
      (if j = 0 then (cos t * v 0 + sin t * v i)^2 - v 0^2 else 0) +
      (if j = i then (cos t * v i - sin t * v 0)^2 - v i^2 else 0) := by
    by_cases h : j = 0
    · simp [turn,h,Ne.symm hi]
    by_cases h' : j = i
    · simp [turn,h',hi]
    simp [turn,h,h']
  rw [← sub_eq_zero,colSq,colSq,← Finset.sum_sub_distrib]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  linear_combination ((v 0)^2 + (v i)^2) * sin_sq_add_cos_sq t

theorem turn_law (hi : i ≠ 0) (t : ℝ) :
    (directions (n+2)).map (turn i t) = directions (n+2) := by
  let A : Vec (n+2) →ₗᵢ[ℝ] Vec (n+2) :=
    { toFun := fun x => toLp 2 (turn i t x.ofLp)
      map_add' := by
        intro x y
        ext j
        simp only [PiLp.add_apply,turn]
        split_ifs <;> ring
      map_smul' := by
        intro c x
        ext j
        simp only [PiLp.smul_apply,
          turn,smul_eq_mul,RingHom.id_apply]
        split_ifs <;> ring
      norm_map' := by
        intro x
        change ‖(toLp 2 (turn i t x.ofLp) : Vec (n+2))‖ = ‖x‖
        have he := (norm_sq_col (turn i t x.ofLp)).trans
          ((turn_sq hi t x.ofLp).trans (norm_sq_col x.ofLp).symm)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he }
  exact directions_rotate (A.toLinearIsometryEquiv rfl)

theorem turn_start (i : Fin (n+2)) (v : Fin (n+2) → ℝ) : turn i 0 v = v := by
  funext j
  unfold turn
  split_ifs with h h' <;> simp_all

theorem turn_continuous (i : Fin (n+2)) (t : ℝ) : Continuous (turn i t) := by
  refine continuous_pi fun j => ?_
  unfold turn
  split_ifs <;> fun_prop

theorem turn_zero_deriv (i : Fin (n+2)) (v : Fin (n+2) → ℝ) (t : ℝ) (hi : i ≠ 0) :
    HasDerivAt (fun y => turn i y v 0) (turn i t v i) t := by
  simpa [turn,hi,sub_eq_add_neg,add_comm,Pi.add_def,Pi.neg_def] using
    (((Real.hasDerivAt_cos t).mul_const (v 0)).add ((Real.hasDerivAt_sin t).mul_const (v i)))

theorem turn_i_deriv (i : Fin (n+2)) (v : Fin (n+2) → ℝ) (t : ℝ) (hi : i ≠ 0) :
    HasDerivAt (fun y => turn i y v i) (-(turn i t v 0)) t := by
  simpa [turn,hi,sub_eq_add_neg,add_comm,Pi.add_def,Pi.neg_def] using
    (((Real.hasDerivAt_cos t).mul_const (v i)).sub ((Real.hasDerivAt_sin t).mul_const (v 0)))

theorem turn_dot_deriv (hi : i ≠ 0) (v u : Fin (n+2) → ℝ) (t : ℝ) :
    HasDerivAt (fun y => colDot (turn i y v) u)
      (turn i t v i * u 0 - turn i t v 0 * u i) t := by
  let G (j : Fin (n+2)) := (if j = 0 then turn i t v i * u 0 else 0) -
    (if j = i then turn i t v 0 * u i else 0)
  have he (j : Fin (n+2)) : HasDerivAt (fun y => turn i y v j * u j) (G j) t := by
    by_cases h : j = 0
    · subst j
      simpa [G,Ne.symm hi] using (turn_zero_deriv i v t hi).mul_const (u 0)
    by_cases h' : j = i
    · subst j
      simpa [G,hi] using (turn_i_deriv i v t hi).mul_const (u i)
    simp only [G,h,h',turn,ite_false,sub_zero]
    exact hasDerivAt_const t _
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j y => turn i y v j * u j)
    (A' := G) (fun j _ => he j)
  simpa only [G,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,colDot] using hd

end CLRT.Favor
