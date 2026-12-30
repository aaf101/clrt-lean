module

public import CLRT.FavorPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Scalar integration by parts on the sphere in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real WithLp

variable {n : ℕ} {i : Fin (n+2)} {v u : Fin (n+2) → ℝ}

variable {f K H : ℝ → ℝ}

theorem field_dot (f : ℝ → ℝ) (v u : Fin (n+2) → ℝ) :
    colDot (field n f v) u = f (v 0) * (u 0 - v 0 * colDot v u) := by
  simp only [field,axis,colDot,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_assoc,sub_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Pi.single_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem part_sum (f K H : ℝ → ℝ) (u v : Fin (n+2) → ℝ) (hv : colSq v = 1) :
    (∑ i, part f K H u i v) - part f K H u 0 v =
      colDot (field n f v) u * H (colDot v u) - negDiv n f (v 0) * K (colDot v u) := by
  let D := deriv f (v 0) * K (colDot v u) + f (v 0) * H (colDot v u) * u 0
  let E := f (v 0) * H (colDot v u) * v 0
  let F := f (v 0) * v 0 * K (colDot v u)
  have he (i) : part f K H u i v = D * v i ^ 2 - E * (v i * u i) - F := by
    unfold part D E F
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,field_dot,negDiv]
  rw [show ∑ i, v i ^ 2 = 1 from hv,show ∑ i, v i * u i = colDot v u from rfl]
  unfold D E F
  ring

theorem lhs_cont (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hh : ContinuousOn H (Icc (-1:ℝ) 1)) (hu : colSq u = 1) :
    ContinuousOn (fun v => colDot (field n f v) u * H (colDot v u)) (unitSet (n+2)) := by
  simp only [field_dot]
  have h : ContinuousOn (fun v => u 0 - v 0 * colDot v u) (unitSet (n+2)) := by
    unfold colDot
    fun_prop
  exact ((coord_comp hf 0).mul h).mul (dot_comp hh hu)

theorem div_cont (n : ℕ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hd : ContinuousOn (deriv f) (Icc (-1:ℝ) 1)) :
    ContinuousOn (negDiv n f) (Icc (-1:ℝ) 1) := by
  unfold negDiv
  fun_prop

/-- `sec:angular`. Integrate the derivative along each coordinate
rotation, then sum over the planes through the chosen axis. -/
theorem integration_by_parts (hf : ∀ x ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ f x)
    (hd : ContinuousOn (deriv f) (Icc (-1:ℝ) 1))
    (hk : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt K (H x) x)
    (hh : ContinuousOn H (Icc (-1:ℝ) 1)) (hu : colSq u = 1) :
    (∫ v, colDot (field n f v) u * H (colDot v u) ∂directions (n+2)) =
      ∫ v, negDiv n f (v 0) * K (colDot v u) ∂directions (n+2) := by
  have hm : ContinuousOn f (Icc (-1:ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hn : ContinuousOn K (Icc (-1:ℝ) 1) :=
    fun x hx => (hk x hx).continuousAt.continuousWithinAt
  have hi (i : Fin (n+2)) := int_unit 0 (part_cont hm hd hn hh hu i)
  have hp : Integrable (fun v => ∑ i, part f K H u i v) (directions (n+2)) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hj := int_unit 0 (lhs_cont hm hh hu)
  have hl : Integrable (fun v => negDiv n f (v 0) * K (colDot v u)) (directions (n+2)) :=
    int_unit 0 ((coord_comp (div_cont n hm hd) 0).mul (dot_comp hn hu))
  have he := integral_congr_ae ((directions_unit (0 : Fin (n+2))).mono
    (fun v hv => part_sum f K H u v hv))
  rw [integral_sub hp (hi 0), integral_finsetSum _ (fun i _ => hi i), integral_sub hj hl] at he
  rw [← sub_eq_zero,← he,sub_eq_zero]
  exact Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun i _ h =>
    part_int hf hd hk hh hu h

end CLRT.Favor
