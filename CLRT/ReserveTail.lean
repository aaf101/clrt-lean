module

public import CLRT.ReserveDefs
public import CLRT.SwapCosh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complementary-shell control for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

private theorem two_axes (n : ℕ) (s v : ℝ) :
    (∫ u, Real.exp (s * u 0 + v * u 1) ∂directions (n+2)) =
      sphereF (0 : Fin (n+2)) (s^2 + v^2) := by
  let y : Fin (n+2) → ℝ := Fin.cons s (Fin.cons v (0 : Fin n → ℝ))
  have h : colSq y = s^2 + v^2 := by
    simp [colSq, y, Fin.sum_univ_succ]
  rw [← h, ← direction_average]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [colDot, y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [mul_comm s, mul_comm v]
  rfl

private theorem two_axes_int (n : ℕ) (s v : ℝ) :
    Integrable (fun u => Real.exp (s*u 0+v*u 1)) (directions (n+2)) := by
  by_contra h
  have hh := two_axes n s v
  rw [integral_undef h] at hh
  exact (sphereF_pos _ (by positivity : 0 ≤ s^2+v^2)).ne' hh.symm

private theorem two_axes_pair (n : ℕ) (a r y : ℝ) (hd : 0 ≤ d) :
    let f := fun u : Fin (n+2) → ℝ => Real.exp (r*u 0) *
      Real.cosh (a*(Real.sqrt y*u 0+Real.sqrt d*u 1))
    Integrable f (directions (n+2)) ∧ (∫ u, f u ∂directions (n+2)) = K n a r y d := by
  intro f
  have he : f = fun u => (Real.exp ((r+a*Real.sqrt y)*u 0+a*Real.sqrt d*u 1) +
      Real.exp ((r-a*Real.sqrt y)*u 0+(-(a*Real.sqrt d))*u 1))/2 := by
    funext u
    unfold f
    rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,
      ← Real.exp_add]
    ring_nf
  rw [he]
  have hi := two_axes_int n (r+a*Real.sqrt y) (a*Real.sqrt d)
  have hj := two_axes_int n (r-a*Real.sqrt y) (-(a*Real.sqrt d))
  refine ⟨(hi.add hj).div_const _,?_⟩
  rw [integral_div,integral_add hi hj,two_axes,two_axes,neg_sq,mul_pow,Real.sq_sqrt hd]
  rfl


private theorem lin_bound {B : ℝ}
    (hb : Real.sqrt y + Real.sqrt d ≤ B) {u : Fin (n+2) → ℝ} (hu : colSq u = 1) :
    |Real.sqrt y*u 0+Real.sqrt d*u 1| ≤ B := by
  have h (i : Fin (n+2)) : |u i| ≤ 1 := by
    have hl : (u i)^2 ≤ 1 := (Finset.single_le_sum (f := fun j => u j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hu
    nlinarith [sq_abs (u i)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (add_le_add (mul_le_of_le_one_right (Real.sqrt_nonneg _) (h _))
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (h _))).trans hb

private theorem cosh_bound {B u : ℝ} (ha : 0 ≤ a) (hu : |u| ≤ B) :
    Real.cosh (a*u) ≤ 1+B^2*a^2*Real.exp (2*B*a) := by
  have hb := (abs_nonneg _).trans hu
  have h : |a*u| ≤ |B*a| := by
    rw [abs_mul,abs_of_nonneg ha,abs_of_nonneg (mul_nonneg hb ha),mul_comm B]
    exact mul_le_mul_of_nonneg_left hu ha
  have hl := Swap.cosh_lipschitz h (show (1:ℝ) ∈ Icc 0 (2*(1/2)) by constructor <;> norm_num)
    (show (0:ℝ) ∈ Icc 0 (2*(1/2)) by constructor <;> norm_num)
  rw [Real.sqrt_one,mul_one,Real.sqrt_zero,mul_zero,Real.cosh_zero,sub_zero,
    abs_one,mul_one,abs_of_nonneg (mul_nonneg hb ha),show 2*(1/2:ℝ)=1 by norm_num,
    Real.sqrt_one,mul_one,← mul_assoc,mul_pow] at hl
  linarith [(le_abs_self _).trans hl]

theorem K_sandwich (n : ℕ) (ha : 0 ≤ a) (r : ℝ) (hd : 0 ≤ d)
    {B : ℝ} (hb : Real.sqrt y + Real.sqrt d ≤ B) :
    let f := sphereF (0:Fin (n+2)) (r^2)
    K n a r y d ∈ Icc f (f * (1+B^2*a^2*Real.exp (2*B*a))) := by
  intro f
  have ht : Integrable (fun u => Real.exp (r*u 0)) (directions (n+2)) := by
    simpa using two_axes_int n r 0
  have he : f = ∫ u, Real.exp (r*u 0) ∂directions (n+2) := by
    simpa [f] using (two_axes n r 0).symm
  obtain ⟨hg,hg'⟩ := two_axes_pair n a r y hd
  rw [he,← hg',← integral_mul_const]
  constructor
  · exact integral_mono ht hg (fun u => le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_cosh _))
  · refine integral_mono_ae hg (ht.mul_const _) ?_
    filter_upwards [directions_unit (0:Fin (n+2))] with u hu
    exact mul_le_mul_of_nonneg_left (cosh_bound ha (lin_bound hb hu))
      (Real.exp_pos _).le

end CLRT.Reserve
