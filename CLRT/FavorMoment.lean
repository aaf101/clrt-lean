module

public import CLRT.FavorDefs
public import CLRT.SphericalSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real Metric

variable {n k : ℕ}

private theorem dot_limit (p v : Fin k → ℝ) (hv : colSq v = 1) :
    |colDot p v| ≤ √(colSq p) := by
  have he : colDot p v = colDot v p := by simp [colDot,mul_comm]
  rw [he]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact sub_nonneg.mp (Oracle.perp_mem v p hv).1

private theorem exponential (j : Fin k) (W p : Fin k → ℝ) (a t : ℝ) :
    (∫ v, exp (t * colDot W v + a * colDot p v) ∂directions k) =
      sphereF j (colSq (fitColumn W p t a)) := by
  rw [← direction_average j]
  apply integral_congr_ae
  refine ae_of_all _ fun v => congrArg exp ?_
  simp only [colDot,fitColumn,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dot_exp_deriv (j : Fin k) (W p : Fin k → ℝ) (a : ℝ) :
    let f := fun t v => exp (t * colDot W v + a * colDot p v)
    let g := fun v => colDot W v * exp (a * colDot p v)
    Integrable g (directions k) ∧
      HasDerivAt (fun t => ∫ v, f t v ∂directions k) (∫ v, g v ∂directions k) 0 := by
  intro f g
  let G := fun t v => colDot W v * f t v
  have hi : Integrable (f 0) (directions k) := by
    by_contra h
    have he := exponential j W p a 0
    change (∫ v, f 0 v ∂directions k) = _ at he
    rw [integral_undef h] at he
    exact (sphereF_pos j (show 0 ≤ colSq (fitColumn W p 0 a) from
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne he
  have hg : G 0 = g := by ext; simp [G,g,f]
  rw [← hg]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := G) (ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun _ => by unfold f colDot; fun_prop) hi
    (by unfold G f colDot; fun_prop) ?_
    (integrable_const (√(colSq W) * exp (√(colSq W)+|a| * √(colSq p)))) ?_
  · filter_upwards [directions_unit j] with v hv
    intro t ht
    rw [mem_ball,Real.dist_eq,sub_zero] at ht
    simp only [G,f,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul (dot_limit W v hv) _ (exp_pos _).le (sqrt_nonneg _)
    rw [exp_le_exp]
    refine add_le_add ((le_abs_self _).trans ?_) ((le_abs_self _).trans ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.le).trans (dot_limit W v hv)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (dot_limit p v hv) (abs_nonneg _)
  · refine ae_of_all _ fun v t _ => ?_
    have he := (((hasDerivAt_id' t).mul_const (colDot W v)).add_const (a*colDot p v)).exp
    simpa only [one_mul,mul_comm (colDot W v),G,f] using he

private theorem moment_exp (n : ℕ) (W p : Fin (n+1) → ℝ) (a : ℝ) :
    (∫ v, colDot W v * exp (a*colDot p v) ∂directions (n+1)) =
      a * colDot W p * sphereF (0:Fin (n+3)) (a^2*colSq p) / ((n:ℝ)+1) := by
  let h := fun t => colSq (fitColumn W p t a)
  have hh : HasDerivAt h (2*a*colDot W p) 0 := by
    have he := hasDerivAt_id' (0:ℝ)
    have hd := (((he.fun_pow 2).mul_const (colSq W)).add
      (((he.const_mul 2).mul_const a).mul_const (colDot W p))).add_const (a^2*colSq p)
    unfold h
    simp only [fitColumn_sq]
    simpa only [Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul,
      mul_one,add_zero,zero_add] using hd
  have hn (t : ℝ) : 0 ≤ h t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd := (sphereF_hasDerivWithinAt (0:Fin (n+1)) 0 (hn 0)).comp_hasDerivAt 0 hh
    (Eventually.of_forall hn)
  have hf := (dot_exp_deriv (0:Fin (n+1)) W p a).2
  simp only [exponential (0:Fin (n+1)) W p a] at hf
  rw [hf.unique hd,show h 0 = a^2 * colSq p by simp [h,fitColumn_sq]]
  push_cast
  field_simp

/-- `sec:angular`. Differentiate the spherical transform in direction W.
The closed formula also covers the two-point sphere and zero shift. -/
theorem transverse (n : ℕ) (W p : Fin (n+1) → ℝ) (a : ℝ) :
    (∫ v, colDot W v * sinh (a * colDot p v) ∂directions (n+1)) =
      a * colDot W p * sphereF (0:Fin (n+3)) (a^2 * colSq p) / ((n:ℝ)+1) := by
  have hi (x : ℝ) := (dot_exp_deriv (0:Fin (n+1)) W p x).1
  simp only [sinh_eq,← neg_mul,← mul_div_assoc,mul_sub,integral_div,integral_sub (hi a) (hi (-a)),
    moment_exp,neg_sq]
  ring

end CLRT.Favor
