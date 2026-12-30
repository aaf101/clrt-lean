module

public import CLRT.KummerSeriesDefs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Signs of the coefficients in Appendix `sec:logproof`

At real parameter values between minus one and zero, all the
nonconstant coefficients are negative. The power series terminates
at both endpoints.
-/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Kummer

variable {s x : ℝ}

private theorem real_step (s : ℝ) (j : ℕ) :
    coeff s (j+1) * ((((j:ℝ)+1)*(j+1/2):ℝ):ℂ) =
      coeff s j * (((s+j):ℝ):ℂ) := by
  push_cast
  rw [← mul_assoc]
  exact coeff_succ _ _

theorem coeff_real (s : ℝ) (j : ℕ) : (coeff s j).im = 0 := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    have h := congrArg Complex.im (real_step s j)
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,ih,zero_mul,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)


private theorem real_rec (s : ℝ) (j : ℕ) :
    (coeff s (j+1)).re = (coeff s j).re * (s+j) / (((j:ℝ)+1)*(j+1/2)) := by
  apply (eq_div_iff (by positivity)).mpr
  simpa only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    using congrArg Complex.re (real_step s j)

theorem coeff_one (s : ℝ) : (coeff s 1).re = 2*s := by
  rw [real_rec s 0,coeff_zero]
  simp
  ring

theorem coeff_neg (hs : s ∈ Ioo (-1:ℝ) 0) (j : ℕ) : (coeff s (j+1)).re < 0 := by
  induction j with
  | zero => simpa only [zero_add,coeff_one] using mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) hs.2
  | succ j ih =>
    rw [real_rec]
    have hp : 0 < s + ↑(j+1) := by push_cast; linarith [hs.1,Nat.cast_nonneg (α := ℝ) j]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih hp) (by positivity)

theorem coeff_pos (hs : 0 < s) (j : ℕ) : 0 < (coeff s j).re := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    rw [real_rec]
    positivity


private theorem coeff_termination {s : ℂ} {j : ℕ} (h : coeff s j * (s+j) = 0) :
    coeff s (j+1) = 0 := by
  have h' := (coeff_succ s j).trans h
  have h₁ : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (half_ne_zero _))).resolve_right h₁

/-- Left endpoint in the root problem preceding `lem:angular`. -/
theorem minus_one (x : ℂ) : M (-1) x = 1-2*x := by
  have hz (j : ℕ) : coeff (-1) (j+2) = 0 := by
    induction j with
    | zero => apply coeff_termination; norm_num
    | succ j ih => apply coeff_termination; rw [ih,zero_mul]
  have h₁ : coeff (-1) 1 = -2 := by
    have h := coeff_succ (-1) 0
    norm_num [coeff_zero] at h
    linear_combination 2*h
  unfold M
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ,coeff_zero,h₁]
    ring
  · intro j hj
    have he : 2 ≤ j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    rw [show j = (j-2)+2 by omega,hz,zero_mul]

/-- Right endpoint in the root problem preceding `lem:angular`. -/
theorem zero_first (x : ℂ) : M 0 x = 1 := by
  have hz (j : ℕ) : coeff 0 (j+1) = 0 := by
    induction j with
    | zero => apply coeff_termination; simp
    | succ j ih => apply coeff_termination; rw [ih,zero_mul]
  unfold M
  rw [tsum_eq_single 0]
  · simp [coeff_zero]
  · rintro (_|j) hj
    · contradiction
    · rw [hz,zero_mul]

end CLRT.Kummer

