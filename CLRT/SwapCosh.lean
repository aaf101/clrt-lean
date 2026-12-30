module

public import CLRT.OracleLeading

@[expose] public section
noncomputable section
open MeasureTheory Real Set ProbabilityTheory
namespace CLRT.Swap

private theorem sinh_bound (x : ℝ) : |sinh x| ≤ |x| * exp |x| := by
  rw [abs_sinh,sinh_eq]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*|x|))) (exp_pos |x|).le
  rw [← exp_add,show -(2*|x|) + |x| = -|x| by ring] at h
  linarith

private theorem cosh_bound (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |cosh x - cosh y| ≤ exp (2*M) * |x^2-y^2| := by
  let b := (x+y)/2
  let d := (x-y)/2
  have hb : |b| ≤ M := by
    unfold b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x y]
  have hd : |d| ≤ M := by
    unfold d
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_sub x y]
  have he : cosh x - cosh y = 2 * sinh b * sinh d := by
    have h₁ := cosh_add b d
    have h₂ := cosh_sub b d
    rw [show b+d=x by unfold b d; ring] at h₁
    rw [show b-d=y by unfold b d; ring] at h₂
    linarith
  have hm (z : ℝ) (h : |z| ≤ M) : |sinh z| ≤ |z| * exp M :=
    (sinh_bound z).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (abs_nonneg _))
  rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hm b hb) (by norm_num))
    (hm d hd) (abs_nonneg _) (by positivity)).trans ?_
  rw [two_mul M,exp_add,show x^2-y^2 = 4*b*d by unfold b d; ring,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [show 0 ≤ |b| * |d| * exp M * exp M by positivity]


/-- The sign-averaged likelihood on the two strips of `sec:logproof`
is Lipschitz in y, with a bound vanishing quadratically in a. -/
theorem cosh_lipschitz {a A C y Y : ℝ} (ht : |A| ≤ |a|)
    (hy : y ∈ Icc 0 (2*C)) (hY : Y ∈ Icc 0 (2*C)) :
    |cosh (A*√y) - cosh (A*√Y)| ≤
      a^2 * exp (2*(|a| * √(2*C))) * |y-Y| := by
  have hm (t : ℝ) (h : t ∈ Icc 0 (2*C)) : |A*√t| ≤ |a| * √(2*C) := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul ht (sqrt_le_sqrt h.2) (sqrt_nonneg _) (abs_nonneg _)
  refine (cosh_bound _ _ _ (hm y hy) (hm Y hY)).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt hy.1,sq_sqrt hY.1,← mul_sub,abs_mul (A^2),abs_of_nonneg (sq_nonneg A),
    ← mul_assoc (exp _) (A^2),mul_comm _ (A^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (exp_pos _).le) (abs_nonneg _)


private theorem density_pair (A x : ℝ) :
    gaussianPDFReal A 1 x + gaussianPDFReal (-A) 1 x =
      2 * gaussianPDFReal 0 1 x * (exp (-(A^2)/2) * cosh (A*√(x^2))) := by
  have h := (div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 2)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)).ne').mp (Scalar.mixture_ratio A x)
  have hp : gaussianPDFReal 0 1 (x + A) = gaussianPDFReal (-A) 1 x := by
    simpa using gaussianPDFReal_sub (μ := 0) (v := 1) x (-A)
  have hc : cosh (A * √(x^2)) = cosh (A*x) := by
    rw [sqrt_sq_eq_abs]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,mul_neg,cosh_neg]
  rw [gaussianPDFReal_sub,zero_add,hp,Scalar.ratio] at h
  rw [hc,h,mul_comm (exp _ * _)]


/-- The signed change of a rule depending on the projected normal
through its square, expressed using the central chi-square law. -/
theorem signed_shift (A : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    (∫ x, f (x^2) ∂gaussianReal A 1) =
      exp (-(A^2)/2) * ∫ y, f y * cosh (A*√y) ∂chiSqLaw 1 := by
  let g := fun x : ℝ => f (x^2)
  have hm : Measurable g := hf.comp (measurable_id.pow_const 2)
  have hi (z : ℝ) : Integrable (fun x => gaussianPDFReal z 1 x * g x) volume :=
    (integrable_gaussianPDFReal z 1).mul_bdd (c := 1) hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have h (z : ℝ) : (∫ x, g x ∂gaussianReal z 1) = ∫ x, gaussianPDFReal z 1 x * g x :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  have hs : (∫ x, g x ∂gaussianReal (-A) 1) = ∫ x, g x ∂gaussianReal A 1 := by
    rw [← gaussianReal_map_neg,integral_map_of_stronglyMeasurable (by fun_prop) hm.stronglyMeasurable]
    simp only [g,neg_sq]
  have hfm : Measurable (fun y => f y * cosh (A*√y)) := by fun_prop
  change (∫ x, g x ∂gaussianReal A 1) = _
  apply (mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).mp
  conv_lhs =>
    rw [two_mul]
    rhs
    rw [← hs]
  rw [h,h,← integral_add (hi A) (hi (-A)),chiSqLaw_one,
    integral_map_of_stronglyMeasurable (by fun_prop) hfm.stronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← add_mul,density_pair,smul_eq_mul]
  unfold g
  ring

end CLRT.Swap
