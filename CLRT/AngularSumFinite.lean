module

public import CLRT.AngularFinite
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passing convergent series and monomials through the finite parts in
`lem:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
namespace CLRT.Kummer

variable {s : ℂ} {v R : ℝ}

/-- `lem:angular`. Constant factors commute with the subtraction and
the restoring term of the finite part. -/
theorem finitePart_const_mul (s : ℂ) (v : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    finitePart s v (fun x => c * f x) = c * finitePart s v f := by
  have he (x : ℝ) : (x:ℂ)^(s-1) * (c*f x - c*f 0) =
      c * ((x:ℂ)^(s-1) * (f x - f 0)) := by ring
  simp only [finitePart,he,intervalIntegral.integral_const_mul]
  ring

/-- `lem:angular`. Normalize the finite part by the factorial denominator. -/
theorem finitePart_div_const (s : ℂ) (v : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    finitePart s v (fun x => f x / c) = finitePart s v f / c := by
  simp only [div_eq_inv_mul,finitePart_const_mul]

/-- `lem:angular`. Multiplication by a positive integer power makes the
finite part an ordinary integral with the shifted exponent. -/
theorem finitePart_shift (hs : -1 < s.re) (hv : 0 < v) (j : ℕ)
    {f : ℂ → ℂ} (hf : ∀ x ∈ Icc (0:ℝ) v, AnalyticAt ℂ f (x:ℂ)) :
    finitePart s v (fun x => (x:ℂ)^j * f x) = finitePart (s+j) v (fun x => f x) := by
  cases j with
  | zero => simp
  | succ j =>
    have hp : 0 < (s + (↑(j+1:ℕ):ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hc : ContinuousOn (fun x : ℝ => f x) (Icc (0:ℝ) v) :=
      fun _ hx => ((hf _ hx).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [finitePart_eq_integral hp hv hc]
    simp only [finitePart, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero,sub_zero,zero_div,add_zero]
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hv.le]
    refine ae_of_all _ fun x hx => ?_

    rw [show s + (↑(j+1:ℕ):ℂ) - 1 = s - 1 + (↑(j+1:ℕ):ℂ) by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),Complex.cpow_natCast,mul_assoc]

private theorem small_real (hR : v < R) {x : ℝ} (hx : x ∈ Icc 0 v) :
    (x:ℂ) ∈ ball (0:ℂ) R := by
  rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
  exact hx.2.trans_lt hR

private theorem finite_near_zero {f : ℂ → ℂ} {B : ℝ} (hv : 0 < v) (hR : v < R)
    (ha : AnalyticOnNhd ℂ f (closedBall (0:ℂ) R))
    (hb : ∀ x ∈ closedBall (0:ℂ) R, ‖f x‖ ≤ B) {x : ℝ} (hx : x ∈ Icc 0 v) :
    ‖f x - f 0‖ ≤ (2*B/R) * x := by
  have hm : MapsTo f (ball (0:ℂ) R) (closedBall (f 0) (2*B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [hb z (ball_subset_closedBall hz),hb 0 (mem_closedBall_self (hv.trans hR).le)])
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball
    (ha.differentiableOn.mono ball_subset_closedBall) hm (small_real hR hx)
  rw [← sub_smul_dslope, norm_smul, sub_zero,Complex.norm_of_nonneg hx.1,mul_comm]
  exact mul_le_mul_of_nonneg_right h hx.1

/-- `lem:angular`. A normally convergent series on a larger disk may be
integrated termwise through the finite part. Schwarz's lemma bounds the
subtracted terms by a summable sequence times the integrable power x^Re s. -/
theorem finitePart_hasSum (hs : -1 < s.re) (hv : 0 < v) (hR : v < R)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {u : ℕ → ℝ}
    (ha : ∀ j, AnalyticOnNhd ℂ (f j) (closedBall (0:ℂ) R)) (hu : Summable u)
    (hb : ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ u j)
    (hg : ∀ x ∈ closedBall (0:ℂ) R, HasSum (fun j => f j x) (g x)) :
    HasSum (fun j => finitePart s v (fun x => f j x))
      (finitePart s v (fun x => g x)) := by
  have h₀ := hg 0 (mem_closedBall_self (hv.trans hR).le)
  simp only [finitePart,Complex.ofReal_zero,intervalIntegral.integral_of_le hv.le]
  refine HasSum.add ?_ ((h₀.mul_left ((v:ℂ)^s)).div_const s)
  apply hasSum_integral_of_dominated_convergence (fun j (x : ℝ) => (2*u j/R) * x^s.re)
  · intro j
    have hc : ContinuousOn (fun x : ℝ => f j x) (Icc (0:ℝ) v) :=
      (ha j).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun _ hx => ball_subset_closedBall (small_real hR hx))
    have hi := finitePart_integrable hs hv hc (L := 2*u j/R)
      (fun x hx => by simpa only [Complex.ofReal_zero] using
        finite_near_zero hv hR (ha j) (hb j) hx)
    simpa only [Complex.ofReal_zero] using hi.aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.sub_re,Complex.one_re,
      Real.rpow_sub_one hx.1.ne']
    exact (mul_le_mul_of_nonneg_left (finite_near_zero hv hR (ha j) (hb j)
      (Ioc_subset_Icc_self hx)) (div_nonneg (Real.rpow_nonneg hx.1.le _) hx.1.le)).trans_eq
      (by rw [mul_left_comm,div_mul_cancel₀ _ hx.1.ne'])
  · exact ae_of_all _ fun x => ((hu.mul_left 2).div_const R).mul_right _
  · simp_rw [tsum_mul_right]
    exact (intervalIntegral.intervalIntegrable_rpow' hs).1.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ((hg _ (ball_subset_closedBall (small_real hR
      (Ioc_subset_Icc_self hx)))).sub h₀).mul_left _

end CLRT.Kummer
