module
public import CLRT.PosteriorScore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The posterior rotation identity in Appendix G (`eq:fisher`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u : Fin k → ℝ} {b t : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

theorem q_int (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f) (j : Fin k)
    (b : ℝ) : Integrable (q b n f) (directions k) := by
  obtain ⟨D,hD⟩ := hl.bounded j
  have he : Measurable (q b n f) := by unfold q weight colDot; fun_prop
  refine Integrable.of_bound he.aestronglyMeasurable (D^2 * exp |b|) ?_
  filter_upwards [directions_unit j] with u hu
  rw [Real.norm_eq_abs,q,abs_mul,abs_pow,abs_of_pos (show 0 < weight b n u from exp_pos _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hD _ hu).2 2) (weight_le hn hu b)
    (exp_pos _).le (sq_nonneg _)

theorem Plane.score_zero (h : Plane n e) (hl : Lip f A) (hm : Measurable f) (j : Fin k)
    (b : ℝ) : Integrable (score b n e f) (directions k) ∧
      (∫ u, score b n e f u ∂directions k) = 0 := by
  obtain ⟨M,hM⟩ := h.uniform_lip hl j b
  have hq := q_int h.axis hl hm j b
  have hs : Measurable (score b n e f) := by
    have hd := derivative_meas f n e
    unfold score q weight colDot; fun_prop
  have hrot (s : ℝ) : Measurable (turn n e s) := by unfold turn colDot; fun_prop
  have hq' (s : ℝ) : Integrable (fun u => q b n f (turn n e s u)) (directions k) :=
    (show MeasurePreserving (turn n e s) (directions k) (directions k) from
      ⟨hrot s,h.law s⟩).integrable_comp_of_integrable hq
  obtain ⟨hi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun s u => q b n f (turn n e s u)) (x₀:=0) (s:=univ) univ_mem
    (Eventually.of_forall fun s => (hq' s).1) (hq' 0) hs.aestronglyMeasurable
    ((directions_unit j).mono hM) (integrable_const M)
    (((directions_unit j).and (hl.differentiable j)).mono fun _ hu => h.diff hu.1 hu.2 b)
  have he (s : ℝ) : (∫ u, q b n f (turn n e s u) ∂directions k) =
      ∫ u, q b n f u ∂directions k := by
    have ha := hq.aestronglyMeasurable
    rw [←h.law s] at ha
    rw [← integral_map (hrot s).aemeasurable ha,h.law]
  simp only [he] at hd
  exact ⟨hi,hd.unique (hasDerivAt_const _ _)⟩

def cross (b : ℝ) (n e : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :=
  f u * derivative f n e u * weight b n u

theorem Plane.moment (h : Plane n e) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) :
    Integrable (fun u => colDot e u * q b n f u) (directions k) := by
  refine (q_int h.axis hl hm j b).mono ?_ ?_
  · exact ((show Measurable (colDot e) by unfold colDot; fun_prop).aestronglyMeasurable.mul
      (q_int h.axis hl hm j b).1)
  filter_upwards [directions_unit j] with u hu
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (dot_abs h.unit hu)

/-- `eq:fisher`. With b here equal to B times the observed length, both
sides have the same omitted Gaussian factor. The weight need only be
Lipschitz on the sphere. -/
theorem Plane.identity (h : Plane n e) (hl : Lip f A) (hm : Measurable f)
    (j : Fin k) (b : ℝ) :
    Integrable (cross b n e f) (directions k) ∧
    b * (∫ u, colDot e u * q b n f u ∂directions k) =
      2 * ∫ u, cross b n e f u ∂directions k := by
  obtain ⟨hi,hz⟩ := h.score_zero hl hm j b
  have hM := (h.moment hl hm j b).const_mul b
  have he : cross b n e f = fun u => (score b n e f u + b * (colDot e u * q b n f u))/2 := by
    ext u; unfold cross score; ring
  rw [he]
  refine ⟨(hi.add hM).div_const _,?_⟩
  rw [integral_div,integral_add hi hM,hz,integral_const_mul]; ring

end CLRT.Fisher.Posterior
