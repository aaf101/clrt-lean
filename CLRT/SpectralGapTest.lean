module

public import CLRT.SpectralGapPicone
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two explicit positive comparison functions for `eq:profile`

The quadratic x²−1 solves the degree-two Hermite equation and vanishes
at 1. Perturb it by a small exponential on the right, and subtract a
small constant from 1−x² on the left. Both comparisons then hold at the
same split point strictly below 1 with a strict gain over eigenvalue 2.
-/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Scale.Gap

def E (L x : ℝ) := Real.exp (L*(x-1))

def right (L ε x : ℝ) := x^2-1 + ε*(2-E L x)

def v (L ε x : ℝ) := 2*x - ε*(L*E L x)

def j (L ε x : ℝ) := 2 - ε*(L^2*E L x)

private theorem deriv_E (L x : ℝ) : HasDerivAt (E L) (L*E L x) x := by
  have h := (((hasDerivAt_id' x).sub_const 1).const_mul L).exp
  convert h using 1
  · rfl
  unfold E
  ring

theorem deriv_right (L ε x : ℝ) : HasDerivAt (right L ε) (v L ε x) x := by
  have h := (((hasDerivAt_id' x).pow 2).sub_const 1).add
    (((deriv_E L x).const_sub 2).const_mul ε)
  convert h using 1
  · rfl
  unfold v
  norm_num
  ring

theorem deriv_v (L ε x : ℝ) : HasDerivAt (v L ε) (j L ε x) x := by
  have h := ((hasDerivAt_id' x).const_mul 2).sub
    (((deriv_E L x).const_mul L).const_mul ε)
  convert h using 1
  · rfl
  unfold j
  ring

theorem continuous_j (L ε : ℝ) : Continuous (j L ε) := by unfold j E; fun_prop


variable {C L ε x δ : ℝ}

private theorem exp_increment (L x : ℝ) : E L x - 1 ≤ L*(x-1)*E L x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L*(x-1))))
    (Real.exp_pos (L*(x-1))).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  unfold E
  linarith

private theorem right_pos (hL : 0 < L) (hε : 0 < ε) (hsmall : ε*L*E L C ≤ 1)
    (hx : x ∈ Icc (1-ε/4) C) : 0 < right L ε x := by
  unfold right
  rcases le_total x 1 with h|h
  · have hh : E L x ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr h))
    nlinarith only [sq_nonneg (x-1),hx.1,hε,mul_le_mul_of_nonneg_left hh hε.le]
  · have he : E L x ≤ E L C := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hL.le)
    have ht := (mul_le_mul_of_nonneg_left he (mul_pos hε hL).le).trans hsmall
    have hm := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)
    nlinarith only [hε,h,hm,mul_le_mul_of_nonneg_left (exp_increment L x) hε.le,
      sq_nonneg (x-1)]


private theorem right_growth (hL : 0 < L) (hC : C+6 ≤ L) (hC' : 1 < C)
    (hsmall : ε*L ≤ 1) (hx : x ∈ Icc (1-ε/4) C) :
    5 ≤ (L^2-L*x+2)*E L x := by
  have he : 1/2 ≤ E L x := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hx.1 hL.le,hsmall]
  have hl : 10 ≤ L^2-L*x+2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show x+6 ≤ L by linarith [hx.2]) hL.le,hC,hC']
  linarith only [mul_le_mul hl he (by norm_num) (by linarith only [hl])]

theorem right_bound (hC : 1 < C) (hL : C+6 ≤ L) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hsmall : ε*L*E L C ≤ 1) (hδ : 0 < δ) (hd : δ*(C^2+2) ≤ ε)
    (hx : x ∈ Icc (1-ε/4) C) :
    0 < right L ε x ∧ (3+δ-1)*right L ε x ≤ x*v L ε x - j L ε x := by
  have hp : 0 < L := by linarith
  have hs : ε*L ≤ 1 := (le_mul_of_one_le_right (mul_pos hε hp).le
    (Real.one_le_exp_iff.mpr (mul_nonneg hp.le (sub_nonneg.mpr hC.le)))).trans hsmall
  have hf : right L ε x ≤ C^2+2 := by
    have he : 0 ≤ E L x := (Real.exp_pos _).le
    unfold right
    nlinarith only [mul_nonneg hε.le he,hε',pow_le_pow_left₀
      (show 0 ≤ x by linarith [hx.1]) hx.2 2]
  have h₁ := (mul_le_mul_of_nonneg_left hf hδ.le).trans hd
  have h₂ := mul_le_mul_of_nonneg_left (right_growth hp hL hC hs hx) hε.le
  refine ⟨right_pos hp hε hsmall hx,?_⟩
  unfold right at h₁
  unfold right v j
  linarith only [h₁,h₂]


def left (δ x : ℝ) := 1-δ-x^2

theorem deriv_left (δ x : ℝ) : HasDerivAt (left δ) (-2*x) x := by
  have h := ((hasDerivAt_id' x).pow 2).const_sub (1-δ)
  convert h using 1
  · rfl
  norm_num

theorem deriv_left_slope (x : ℝ) : HasDerivAt (fun t => -2*t) (-2) x := by
  simpa using (hasDerivAt_id' x).const_mul (-2)

theorem left_bound {d : ℝ} (hδ : 0 < δ) (hd : δ ≤ (1-d^2)/2)
    (hx : x ∈ Icc (0:ℝ) d) :
    0 < left δ x ∧ (3+δ-1)*left δ x ≤ x*(-2*x)-(-2) := by
  unfold left
  constructor
  · linarith only [hδ,hd,pow_le_pow_left₀ hx.1 hx.2 2]
  · linarith only [hδ,mul_nonneg hδ.le (sq_nonneg x),sq_nonneg δ]

end CLRT.Scale.Gap

