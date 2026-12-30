module

public import CLRT.FavorOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The derivative of the contribution from one plane in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real WithLp

variable {n : ℕ} {i : Fin (n+2)} {v u : Fin (n+2) → ℝ}

variable {f K H : ℝ → ℝ}

theorem dot_mem (hv : colSq v = 1) (hu : colSq u = 1) :
    colDot v u ∈ Icc (-1:ℝ) 1 := by
  have h := sub_nonneg.mp (Oracle.perp_mem v u hv).1
  rw [hu] at h
  exact ⟨by nlinarith,by nlinarith⟩

theorem coord_comp (h : ContinuousOn f (Icc (-1:ℝ) 1)) (i : Fin (n+2)) :
    ContinuousOn (fun v : Fin (n+2) → ℝ => f (v i)) (unitSet (n+2)) :=
  h.comp (continuous_apply i).continuousOn (fun _ hv => coordinate_mem hv i)

theorem dot_comp (h : ContinuousOn K (Icc (-1:ℝ) 1)) (hu : colSq u = 1) :
    ContinuousOn (fun v => K (colDot v u)) (unitSet (n+2)) :=
  h.comp (f := fun v => colDot v u) (by unfold colDot; fun_prop) (fun _ hv => dot_mem hv hu)

def part (f K H : ℝ → ℝ) (u : Fin (n+2) → ℝ) (i : Fin (n+2)) (v : Fin (n+2) → ℝ) :=
  (deriv f (v 0) * v i * v i + f (v 0) * (-v 0)) * K (colDot v u) +
    f (v 0) * v i * (H (colDot v u) * (v i * u 0 - v 0 * u i))

theorem part_cont (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hd : ContinuousOn (deriv f) (Icc (-1:ℝ) 1))
    (hk : ContinuousOn K (Icc (-1:ℝ) 1)) (hh : ContinuousOn H (Icc (-1:ℝ) 1))
    (hu : colSq u = 1) (i : Fin (n+2)) :
    ContinuousOn (part f K H u i) (unitSet (n+2)) := by
  have hc (j : Fin (n+2)) : ContinuousOn (fun v => v j) (unitSet (n+2)) :=
    (continuous_apply j).continuousOn
  have hg := coord_comp hf (0 : Fin (n+2))
  have hj := coord_comp hd (0 : Fin (n+2))
  exact ((((hj.mul (hc i)).mul (hc i)).add (hg.mul (hc 0).neg)).mul (dot_comp hk hu)).add
    ((hg.mul (hc i)).mul ((dot_comp hh hu).mul (((hc i).mul continuousOn_const).sub
      ((hc 0).mul continuousOn_const))))

theorem part_int (hf : ∀ x ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ f x)
    (hd : ContinuousOn (deriv f) (Icc (-1:ℝ) 1))
    (hk : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt K (H x) x)
    (hh : ContinuousOn H (Icc (-1:ℝ) 1)) (hu : colSq u = 1) (hi : i ≠ 0) :
    (∫ v, part f K H u i v ∂directions (n+2)) = 0 := by
  have hm : ContinuousOn f (Icc (-1:ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hn : ContinuousOn K (Icc (-1:ℝ) 1) :=
    fun x hx => (hk x hx).continuousAt.continuousWithinAt
  let F := fun v : Fin (n+2) → ℝ => f (v 0) * v i * K (colDot v u)
  have hF : ContinuousOn F (unitSet (n+2)) :=
    ((coord_comp hm 0).mul (continuous_apply i).continuousOn).mul (dot_comp hn hu)
  refine orbit_derivative hi hF (part_cont hm hd hn hh hu i) ?_
  intro v hv t
  have hT := (turn_sq hi t v).trans hv
  have hx := (hf _ (coordinate_mem hT 0)).hasDerivAt.comp t (turn_zero_deriv i v t hi)
  have hy := (hk _ (dot_mem hT hu)).comp t (turn_dot_deriv hi v u t)
  exact (hx.fun_mul (turn_i_deriv i v t hi)).fun_mul hy

end CLRT.Favor
