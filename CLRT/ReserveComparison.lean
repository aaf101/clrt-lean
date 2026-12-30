module

public import CLRT.ReserveDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directional derivative comparison for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

private theorem exp_slope {v : ℝ} (hv : 0 ≤ v) :
    (1-v)*Real.exp (2*v) ≤ 1+v := by
  let f := fun x : ℝ => 1+x-(1-x)*Real.exp (2*x)
  have h : Monotone f := by
    apply monotone_of_deriv_nonneg
    · unfold f;fun_prop
    intro x
    have hd : HasDerivAt f (1-(1-2*x)*Real.exp (2*x)) x := by
      have hx := hasDerivAt_id' x
      convert (hx.const_add 1).sub ((hx.const_sub 1).mul (hx.const_mul 2).exp) using 1
      ring
    rw [hd.deriv,sub_nonneg]
    exact (mul_le_mul_of_nonneg_right
      (show 1-2*x ≤ Real.exp (-(2*x)) by linarith [Real.add_one_le_exp (-(2*x))])
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  simpa [f,sub_nonneg] using h hv

private theorem coord_int (j : Fin k) {w : ℝ} (hw : 0 ≤ w) :
    Integrable (fun u => Real.exp (Real.sqrt w * u j)) (directions k) := by
  by_contra hh
  have hn := sphereF_pos j hw
  rw [sphereF,integral_undef hh] at hn
  exact hn.false

theorem sphereF_shift (j : Fin k) {u w v : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u ≤ w) (h : Real.sqrt w ≤ Real.sqrt u + v) :
    sphereF j w ≤ sphereF j u * Real.exp v := by
  rw [sphereF,sphereF,← integral_mul_const]
  refine integral_mono_ae (coord_int j hw) ((coord_int j hu).mul_const _) ?_
  filter_upwards [directions_unit j] with x hx
  have he : (x j)^2 ≤ 1 := (Finset.single_le_sum (f := fun i => x i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hx
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr (Real.sqrt_le_sqrt huw))
    (show x j ≤ 1 by nlinarith)]


/-- The symmetric contrast of the two derivative kernels has relative size
at most both the shift magnitude and one. -/
theorem contrast (j : Fin k) {v m : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hm : 0 ≤ m) :
    let P := sphereF j ((r+v)^2+m)
    let N := sphereF j ((r-v)^2+m)
    P-N ≤ min v 1 * (P+N) := by
  intro P N
  have hp : 0 < P := sphereF_pos j (by positivity)
  have hn : 0 < N := sphereF_pos j (by positivity)
  rcases le_total 1 v with h|h
  · rw [min_eq_right h]
    linarith
  rw [min_eq_left h]
  have he : Real.sqrt ((r+v)^2+m) ≤ Real.sqrt ((r-v)^2+m)+2*v := by
    have hl := Real.sqrt_le_sqrt (le_add_of_nonneg_right hm (a:=(r-v)^2))
    rw [Real.sqrt_sq_eq_abs] at hl
    have hu := (le_abs_self _).trans hl
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left hu hv,
      Real.sq_sqrt (show 0 ≤ (r-v)^2+m by positivity)]
  have hb : P ≤ N * Real.exp (2*v) := sphereF_shift j (by positivity)
    (by positivity) (by nlinarith) he
  have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)
  linarith only [hh,mul_le_mul_of_nonneg_left (exp_slope hv) hn.le]

def kd (n : ℕ) (a r y d : ℝ) :=
  let P := sphereF (0:Fin (n+2+2)) ((r+a*Real.sqrt y)^2+a^2*d)
  let N := sphereF (0:Fin (n+2+2)) ((r-a*Real.sqrt y)^2+a^2*d)
  a^2 * (P+N) / (4*((n:ℝ)+2))

def pathDerivative (n : ℕ) (a r y d m : ℝ) :=
  let v := a*Real.sqrt y
  let P := sphereF (0:Fin (n+2+2)) ((r+v)^2+a^2*d)
  let N := sphereF (0:Fin (n+2+2)) ((r-v)^2+a^2*d)
  a^2 * ((1-m)*(P+N) - (m*r/v)*(P-N)) / (4*((n:ℝ)+2))

theorem kd_pos (n : ℕ) (ha : 0 < a) (r y : ℝ) (hd : 0 ≤ d) : 0 < kd n a r y d := by
  unfold kd
  apply div_pos _ (by positivity)
  exact mul_pos (by positivity) (add_pos (sphereF_pos _ (by positivity))
    (sphereF_pos _ (by positivity)))


theorem path_derivative (n : ℕ) (ha : 0 < a) (r : ℝ) {f : ℝ → ℝ} {m : ℝ}
    (hd : 0 < d) (hy : 0 < f d) (hf : HasDerivAt f (-m) d) :
    HasDerivAt (fun u => K n a r (f u) u) (pathDerivative n a r (f d) d m) d := by
  have h₁ := (hf.sqrt hy.ne').const_mul a
  have h₂ := (hasDerivAt_id' d).const_mul (a^2)
  have hp := ((h₁.const_add r).fun_pow 2).add h₂
  have hn := ((h₁.const_sub r).fun_pow 2).add h₂
  have hp' := (sphereF_hasDerivAt (0:Fin (n+2)) (0:Fin (n+2+2))
    (show 0 < (r+a*Real.sqrt (f d))^2+a^2*d by positivity)).comp d hp
  have hn' := (sphereF_hasDerivAt (0:Fin (n+2)) (0:Fin (n+2+2))
    (show 0 < (r-a*Real.sqrt (f d))^2+a^2*d by positivity)).comp d hn
  convert (hp'.add hn').div_const 2 using 1
  · rfl
  simp only [pathDerivative,Nat.cast_add,Nat.cast_ofNat]
  have hq := Real.sqrt_pos.mpr hy
  field_simp
  ring

theorem derivative_lower (n : ℕ) (ha : 0 < a) (hr : 0 ≤ r) (hy : 0 < y)
    (hd : 0 ≤ d) {m δ : ℝ} (hm : 0 ≤ m)
    (hh : m + m*r/(a*Real.sqrt y) * min (a*Real.sqrt y) 1 ≤ 1-δ) :
    δ * kd n a r y d ≤ pathDerivative n a r y d m := by
  let v := a*Real.sqrt y
  let P := sphereF (0:Fin (n+2+2)) ((r+v)^2+a^2*d)
  let N := sphereF (0:Fin (n+2+2)) ((r-v)^2+a^2*d)
  have hv : 0 < v := by unfold v;positivity
  have hPN : 0 ≤ P+N := add_nonneg (sphereF_pos _ (by positivity)).le
    (sphereF_pos _ (by positivity)).le
  have hb : P-N ≤ min v 1 * (P+N) :=
    contrast (0:Fin (n+2+2)) hr hv.le (by positivity)
  have hc : (m*r/v)*(P-N) ≤ (1-δ-m)*(P+N) := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold v;linarith) hPN
  unfold kd pathDerivative
  rw [← mul_div_assoc,mul_left_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  change δ * (P+N) ≤ (1-m)*(P+N) - (m*r/v)*(P-N)
  linarith

end CLRT.Reserve
