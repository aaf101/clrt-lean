module

public import CLRT.KummerSigns
public import CLRT.KummerSeries
public import CLRT.KummerODE

@[expose] public section
noncomputable section
open Set
namespace CLRT.Kummer

variable {s x : ℝ}

theorem real_M (s x : ℝ) : (M s x).im = 0 := by
  rw [M,Complex.im_tsum (summable_M _ _)]
  simp only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,coeff_real,
    mul_zero,zero_mul,zero_add,tsum_zero]

theorem real_series (s x : ℝ) :
    HasSum (fun j => (coeff s j).re * x^j) (M s x).re := by
  have h := Complex.hasSum_re (summable_M s x).hasSum
  simpa only [M,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using h


/-- `eq:Kummerbound`. Positivity at real parameters s+m with m ≥ 1
controls the finite set of terms beyond the large-m comparison. -/
theorem positive_M (hs : 0 < s) (hx : 0 ≤ x) : 0 < (M s x).re := by
  refine hasSum_lt (i := 0) ?_ ?_ hasSum_zero (real_series s x)
  · exact fun j => mul_nonneg (coeff_pos hs j).le (pow_nonneg hx _)
  · simp [coeff_zero]

/-- Strict monotonicity in the second argument before `lem:angular`.
The zeroth coefficient is constant. Every other coefficient is negative. -/
theorem decreasing_M (hs : s ∈ Ioo (-1:ℝ) 0) :
    StrictAntiOn (fun x : ℝ => (M s x).re) (Ici 0) := by
  intro x hx y _ hxy
  refine hasSum_lt (i := 1) ?_ ?_ (real_series s y) (real_series s x)
  · rintro (_|j)
    · simp
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy.le _) (coeff_neg hs j).le
  · simpa only [pow_one] using mul_lt_mul_of_neg_left hxy (coeff_neg hs 0)


/-- Nonzero argument derivative throughout the negative-parameter strip
at nonnegative real arguments, as needed for the moving boundary. -/
theorem derivative_neg (hs : s ∈ Ioo (-1:ℝ) 0) (hx : 0 ≤ x) :
    (deriv (M s) x).re < 0 := by
  have he := Complex.hasSum_re (hasSum_deriv_M s x)
  have ht (j : ℕ) :
      (coeff s (j+1) * ((j:ℂ)+1) * (x:ℂ)^j).re =
        (coeff s (j+1)).re * ((j:ℝ)+1) * x^j := by
    simp [Complex.mul_re,← Complex.ofReal_pow]
  simp_rw [ht] at he
  refine hasSum_lt (i := 0) ?_ ?_ he hasSum_zero
  · exact fun j => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (coeff_neg hs j).le (by positivity)) (pow_nonneg hx j)
  · simpa using coeff_neg hs 0

/-- Existence of the real Kummer zero preceding `lem:angular`. -/
theorem exists_root (hx : 1/2 < x) : ∃ s ∈ Ioo (-1:ℝ) 0, M s x = 0 := by
  let f (r : ℝ) := (M r x).re
  have hc : Continuous f :=
    Complex.continuous_re.comp ((entire_s x).continuous.comp Complex.continuous_ofReal)
  have h : (0:ℝ) ∈ Ioo (f (-1)) (f 0) := by
    simp [f,minus_one,zero_first,Complex.mul_re]
    linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0) hc.continuousOn h
  exact ⟨s,hs,Complex.ext he (real_M s x)⟩

end CLRT.Kummer
