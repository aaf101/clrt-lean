module

public import CLRT.SingularityPositiveDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positivity for kernels with a bounded logarithmic derivative

For `lem:singularity`, the differential equation yields a triangular
recursion for the Taylor coefficients. A geometric majorant on the
preceding terms keeps all coefficients positive up to order linear in
the large parameter.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace CLRT.Singularity

variable {P r b M δ : ℝ} {u c : ℕ → ℝ}

private theorem tail_small (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, (∑ i ∈ Finset.range j, M * (δ/r)^(i+1)) ≤ b / 2 := by
  let δ := r*b/(b+2*M)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (M+b/2)*(δ/r) = b/2 := by
    unfold δ
    field_simp
    ring
  refine ⟨δ,hδ,?_⟩
  intro j
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    rw [Finset.sum_range_succ', zero_add, pow_one]
    have hs : (∑ i ∈ Finset.range j, M*(δ/r)^(i+1+1)) =
        (∑ i ∈ Finset.range j, M*(δ/r)^(i+1))*(δ/r) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ _ (i+1), mul_assoc])
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ δ/r by positivity), he]

private theorem convolution_ge (hr : 0 < r) (hM : 0 < M) (hu : b ≤ u 0)
    (hbound : ∀ i, |u i| ≤ M / r^i) {j : ℕ}
    (hsmall : (∑ i ∈ Finset.range j, M * (δ/r)^(i+1)) ≤ b / 2)
    (hpos : 0 < c j) (hprev : ∀ i ≤ j, |c (j-i)| ≤ δ^i*c j) :
    b/2 * c j ≤ ∑ i ∈ Finset.range (j+1), u i * c (j-i) := by
  have hsum : -(∑ i ∈ Finset.range j, u (i+1) * c (j-(i+1))) ≤
      (∑ i ∈ Finset.range j, M * (δ/r)^(i+1)) * c j := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (hbound (i+1)) (hprev (i+1) (Finset.mem_range.mp hi))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  rw [Finset.sum_range_succ', Nat.sub_zero]
  linarith only [hsum, mul_le_mul_of_nonneg_right hsmall hpos.le,
    mul_le_mul_of_nonneg_right hu hpos.le]

private theorem grow (hP : 0 < P) (hr : 0 < r) (hM : 0 < M) (hδ : 0 < δ)
    (hu : b ≤ u 0) (hbound : ∀ i, |u i| ≤ M / r^i)
    (hsmall : ∀ j : ℕ, (∑ i ∈ Finset.range j, M * (δ/r)^(i+1)) ≤ b / 2)
    (hc : 0 < c 0)
    (he : ∀ j : ℕ, (j+1:ℝ) * c (j+1) = P * ∑ i ∈ Finset.range (j+1), u i * c (j-i))
    (j : ℕ) (hj : (j:ℝ) ≤ P*(δ*(b/2))) :
    0 < c j ∧ ∀ i ≤ j, |c (j-i)| ≤ δ^i*c j := by
  induction j with
  | zero =>
    refine ⟨hc, ?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, Nat.sub_zero, pow_zero, one_mul, abs_of_pos hc]
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    obtain ⟨hpos,hprev⟩ := ih ((le_add_of_nonneg_right zero_le_one).trans hj)
    have h := convolution_ge hr hM hu hbound (hsmall j) hpos hprev
    have hstep : c j ≤ δ*c (j+1) := by
      apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
      rw [mul_left_comm, he]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ δ*P by positivity),
        mul_le_mul_of_nonneg_right hj hpos.le]
    have hnext := pos_of_mul_pos_right (hpos.trans_le hstep) hδ.le
    refine ⟨hnext,?_⟩
    rintro (_|i) hi
    · rw [Nat.sub_zero,pow_zero,one_mul,abs_of_pos hnext]
    · rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]
      exact (hprev i (Nat.le_of_succ_le_succ hi)).trans
        (mul_le_mul_of_nonneg_left hstep (by positivity))

/-- `lem:singularity`. Uniform positivity through order proportional to
the large parameter, for scalar coefficients obeying the logarithmic
derivative recursion. -/
theorem scalar_positive (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : ℝ} {u c : ℕ → ℝ}, 0 < P → b ≤ u 0 →
      (∀ i, |u i| ≤ M / r^i) → 0 < c 0 →
      (∀ j : ℕ, (j+1:ℝ) * c (j+1) = P * ∑ i ∈ Finset.range (j+1), u i * c (j-i)) →
      ∀ j : ℕ, K*j ≤ P → 0 < c j := by
  obtain ⟨δ,hδ,hsmall⟩ := tail_small hr hb hM
  refine ⟨1/(δ*(b/2)),by positivity,?_⟩
  intro P u c hP hu hbound hc he j hj
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hj
  exact (grow hP hr hM hδ hu hbound hsmall hc he j hj).1

/-- `lem:singularity`. The kernel's Taylor coefficients are positive
when the large parameter exceeds a constant times their order. The
constant depends only on the logarithmic derivative bounds and radius. -/
theorem coeff_positive {r b M : ℝ} (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F h : ℂ → ℂ} {P x : ℝ}, 0 < P →
      AnalyticAt ℂ F (x:ℂ) → (∀ᶠ y : ℝ in 𝓝 x, (F y).im = 0) →
      0 < (F x).re → AnalyticOnNhd ℂ h (closedBall (x:ℂ) r) →
      b ≤ (h x).re → (∀ z ∈ closedBall (x:ℂ) r, ‖h z‖ ≤ M) →
      (∀ᶠ z in 𝓝 (x:ℂ), deriv F z = P * (h z * F z)) →
      ∀ j : ℕ, K*j ≤ P → 0 < (coeff F x j).re := by
  obtain ⟨K,hK,h⟩ := scalar_positive hr hb hM
  refine ⟨K,hK,?_⟩
  intro F H P x hP hF hre hpos hH h₀ hbound he
  apply h (u := fun i => (coeff H x i).re) (c := fun i => (coeff F x i).re) hP
  · simpa [coeff] using h₀
  · exact fun i => (Complex.abs_re_le_norm _).trans (coeff_bound hr hH hbound i)
  · simpa [coeff] using hpos
  intro j
  have hrec := congrArg Complex.re
    (coeff_rec hF (hH _ (mem_closedBall_self hr.le)) he j)
  rw [Complex.re_ofReal_mul, Complex.re_sum] at hrec
  simpa only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.natCast_re,
    Complex.one_re, coeff_real hF hre, mul_zero, sub_zero] using hrec

end CLRT.Singularity
