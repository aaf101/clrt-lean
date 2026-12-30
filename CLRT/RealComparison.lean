module

public import CLRT.AngularKernelLaw
public import CLRT.LocalCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the two boundary values on the real interval

For w ≤ 0 the root i√(−wc) in Appendix C.2 interchanges the two
signs of the real kernel. Their average is unchanged. Both points
use the same q, so the subtraction of the null terms cancels.
-/

@[expose] public section
noncomputable section

namespace CLRT.Scale

variable {k : ℕ} {A w c X q z : ℝ}

/-- `eq:compare`. The two real centers are strictly feasible under
the single inequality z² < qc. -/
theorem real_centers (hA : 0 < A) (hw : w ≤ 0) (hc : 0 < c)
    (hX : X = A^2 * (1-w)) (hq : q = X - c)
    (hz : z = A * Real.sqrt (-w*c)) (hpos : z^2 < q*c) :
    0 < X ∧ 0 < q ∧ 0 ≤ z ∧ z^2 < A^2*q ∧ 0 < A^2-z^2/q := by
  have hQ : 0 < q := pos_of_mul_pos_left ((sq_nonneg z).trans_lt hpos) hc.le
  have hX' : 0 < X := by linarith
  have he : z^2 = A^2 * (-w*c) := by
    rw [hz, mul_pow, Real.sq_sqrt (mul_nonneg (neg_nonneg.mpr hw) hc.le)]
  have hca : c < A^2 := by
    have h : c*c < A^2*c := by
      rw [he,hq,hX] at hpos
      linarith
    exact (mul_lt_mul_iff_left₀ hc).mp h
  have hzz : z^2 < A^2*q := hpos.trans (by rw [mul_comm _ q]; gcongr)
  exact ⟨hX',hQ,hz.symm ▸ mul_nonneg hA.le (Real.sqrt_nonneg _),hzz,
    sub_pos.mpr ((div_lt_iff₀ hQ).mpr hzz)⟩

private theorem pos_arg (a b : ℝ) (hQ : 0 < q) (hzz : z^2 < A^2*q) :
    0 ≤ a^2*A^2 + b^2*q + 2*a*b*z := by
  apply nonneg_of_mul_nonneg_right _ hQ
  linarith only [sq_nonneg (a*z + b*q),
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hzz.le)]

private theorem zero_arg (x : Alt) (hX : X = A^2 * (1-w)) (hq : q = X - c) :
    Yzero A w c x = ↑(x.a^2 * X + x.b^2 * q) := by
  have hs : radius x ^ 2 = x.a ^ 2 + x.b ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [Yzero, ← Complex.ofReal_pow (radius x), hs, hq, hX]
  push_cast
  ring

private theorem shifted_arg (x : Alt) (hX : X = A^2 * (1-w)) (hq : q = X - c) (s : ℝ) :
    Yzero A w c x + x.a * step A w (Complex.I * s) x =
      ↑(x.a^2*A^2 + x.b^2*q - 2*x.a*x.b*(A*s) : ℝ) := by
  rw [zero_arg x hX hq, step, hX]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem real_integrand (i : Fin k) (x : Alt)
    (hX : X = A^2 * (1-w)) (hq : q = X - c) (hz : z = A * Real.sqrt (-w*c))
    (hX' : 0 < X) (hQ : 0 < q) (hzz : z^2 < A^2*q) :
    comparison k A w c (Complex.I * Real.sqrt (-w*c)) x =
      ↑(Bdiff (sphereF i) x ((q,z),A^2-z^2/q) - Bdiff (sphereF i) x ((q,0),X) : ℝ) := by
  let s := Real.sqrt (-w*c)
  have hh : -(Complex.I * s) = Complex.I * ((-s : ℝ) : ℂ) := by push_cast; ring
  have h₀ : 0 ≤ x.a^2 * X + x.b^2 * q := by positivity
  have hplus := pos_arg x.a x.b hQ hzz
  have hminus : 0 ≤ x.a^2 * A^2 + x.b^2 * q - 2*x.a*x.b*z := by
    linarith only [pos_arg (-x.a) x.b hQ hzz]
  simp only [comparison]
  dsimp only [s] at hh
  rw [hh, shifted_arg x hX hq, shifted_arg x hX hq, mul_neg, ← hz, mul_neg, sub_neg_eq_add,
    zero_arg x hX hq, sphereEntire_real i hminus, sphereEntire_real i hplus, sphereEntire_real i h₀]
  simp only [Bdiff, likelihoodDiff, kernel, sub_add_cancel, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero, mul_zero, sub_zero]
  push_cast
  ring

/-- `eq:J`. Undo the two derivative normalizations in the complex
identity before comparing its real values. -/
theorem N_mul_Tavg (i : Fin k) (μ : FinitePrior Alt) (hA : 0 < A) (w c r : ℂ) :
    (N i A μ : ℂ) * Tavg i A μ w c r =
      ∑ x : μ.indices, (μ.weight x : ℂ) * comparison k A w c r x := by
  rw [Tavg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hn : (N i A μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (N_pos i hA μ).ne'
  have hd : ((deriv (sphereF i) ((A * radius x)^2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (sphereF_deriv_pos i (sq_pos_of_pos (mul_pos hA (radius_pos x)))).ne'
  rw [derivativeWeight, J, Complex.ofReal_div, Complex.ofReal_mul]
  rw [mul_pow] at hd
  field_simp

/-- `eq:compare`. On the negative real interval N times the continued
comparison equals the value of W at the center with projection z
minus the value at the orthogonal center, in that order. -/
theorem real_comparison (n : ℕ) (μ : FinitePrior Alt)
    (hA : 0 < A) (hw : w ≤ 0) (hc : 0 < c)
    (hX : X = A^2 * (1-w)) (hq : q = X - c)
    (hz : z = A * Real.sqrt (-w*c)) (hpos : z^2 < q*c) :
    (N (0 : Fin (n+2)) A μ : ℂ) *
      Tavg (0 : Fin (n+2)) A μ w c (Complex.I * Real.sqrt (-w*c)) =
      ↑(mixAt n μ ((q,z),A^2-z^2/q) - mixAt n μ ((q,0),X) : ℝ) := by
  obtain ⟨hX',hQ,_,hzz,_⟩ := real_centers hA hw hc hX hq hz hpos
  rw [N_mul_Tavg _ _ hA, mixAt, mixAt, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_integrand (0 : Fin (n+2)) x hX hq hz hX' hQ hzz, ← mul_sub, Complex.ofReal_mul]


/-- `eq:compare` in the normalized form for the two-box estimates.
For the real centers the feasibility condition amounts to c < A². -/
theorem real_comparison_norm (n : ℕ) (μ : FinitePrior Alt)
    (hA : 0 < A) (hw : w ≤ 0) (hc : 0 < c)
    (hX : X = A^2 * (1-w)) (hq : q = X - c)
    (hz : z = A * Real.sqrt (-w*c)) (hlt : c < A^2) :
    ‖Tavg (0 : Fin (n+2)) A μ w c (Complex.I * Real.sqrt (-w*c))‖ =
      |mixAt n μ ((q,z),A^2-z^2/q) - mixAt n μ ((q,0),X)| / N (0 : Fin (n+2)) A μ := by
  have hpos : z^2 < q*c := by
    rw [hz,mul_pow,Real.sq_sqrt (mul_nonneg (neg_nonneg.mpr hw) hc.le),hq,hX]
    linarith only [mul_lt_mul_of_pos_right hlt hc]
  have hh := congrArg norm (real_comparison n μ hA hw hc hX hq hz hpos)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (N_pos _ hA μ).le,
    Complex.norm_real, Real.norm_eq_abs] at hh
  rw [eq_div_iff (N_pos _ hA μ).ne', mul_comm]
  exact hh

end CLRT.Scale
