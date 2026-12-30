module

public import CLRT.AngularMixtureGaussian

/-! The `sec:logproof` boundary coordinate and angular kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.AngularMixture

variable {k : ℕ}

def K (l v c U : ℝ) : ℝ :=
  Real.exp (l * (c-U) * v / 2) * Real.cosh (l * Real.sqrt (c*U*v*(1-v)))

def KC (l : ℂ) (v c U : ℝ) : ℂ :=
  Complex.exp (l * (c-U:ℝ) * v / 2) * Complex.cosh (l * Real.sqrt (c*U*v*(1-v)))

theorem K_ofReal (l v c U : ℝ) : (K l v c U : ℂ) = KC l v c U := by
  simp only [K,KC,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_cosh,
    Complex.ofReal_div,Complex.ofReal_ofNat]

def U (c : ℝ) (p : Columns k) : ℝ := colDot p.1 p.2 ^ 2 / c

private theorem boundary_sq {x q z c : ℝ} (hc : 0 < c) (hb : lrStatistic x q z = c) :
    x = q + c - z^2 / c := by
  have he : (q + c - x) * c = z^2 := by
    rw [← hb]
    unfold lrStatistic gramPlus
    linarith only [Real.sq_sqrt (show 0 ≤ (x-q)^2 + 4*z^2 by positivity)]
  rw [← he,mul_div_cancel_right₀ _ hc.ne']
  ring

/-- `sec:logproof`. The boundary identities hold even at T = 0. -/
theorem boundary_geometry (p : Columns k) {c : ℝ} (hc : 0 < c)
    (hb : lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) = c) :
    colSq p.1 = colSq p.2 + c - U c p ∧
    U c p ∈ Icc 0 (colSq p.2) ∧
    U c p = colSq p.2 * (1 - (colSq p.1 - colDot p.1 p.2 ^ 2 / colSq p.2) /
      (colSq p.2 + c)) := by
  have hq : 0 ≤ colSq p.2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : 0 < colSq p.2 + c := by positivity
  have hu : c * U c p = colDot p.1 p.2 ^ 2 := by
    rw [U,mul_div_cancel₀ _ hc.ne']
  have hx : colSq p.1 = colSq p.2 + c - U c p := boundary_sq hc hb
  have he : U c p ∈ Icc 0 (colSq p.2) := by
    refine ⟨div_nonneg (sq_nonneg _) hc.le,?_⟩
    have hz : colDot p.1 p.2 ^ 2 ≤ colSq p.1 * colSq p.2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p.1 p.2
    rw [← hu,hx] at hz
    apply le_of_mul_le_mul_left _ ht
    linarith only [hz]
  refine ⟨hx,he,?_⟩
  rcases hq.eq_or_lt with hq|hq
  · rw [← hq,zero_mul]
    exact le_antisymm (he.2.trans_eq hq.symm) he.1
  · rw [hx,← hu]
    field_simp
    ring

private theorem cross_term (l : ℂ) (x q z v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    l * ((Real.sqrt v ^ 2 * x + 2 * Real.sqrt v * Real.sqrt (1-v) * z +
      Real.sqrt (1-v)^2 * q : ℝ):ℂ) / 2 =
      l * q / 2 + l * (x-q:ℝ) * v / 2 + l * ((Real.sqrt v * Real.sqrt (1-v) * z:ℝ):ℂ) := by
  rw [Real.sq_sqrt hv.1,Real.sq_sqrt (sub_nonneg.mpr hv.2)]
  push_cast
  ring

/-- `sec:logproof`. Off-boundary exponential and hyperbolic factors. -/
theorem mixC_formula (l : ℂ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (p : Columns k) :
    mixC l v p =
      Complex.exp (l * colSq p.2 / 2) *
      Complex.exp (l * (colSq p.1 - colSq p.2 : ℝ) * v / 2) *
      Complex.cosh (l * (Real.sqrt v * Real.sqrt (1-v) * colDot p.1 p.2 : ℝ)) := by
  rw [mixC,fitColumn_sq,fitColumn_sq,neg_sq,mul_neg,neg_mul,neg_mul,← mul_neg,
    cross_term _ _ _ _ _ hv,cross_term _ _ _ _ _ hv,mul_neg,Complex.ofReal_neg,
    mul_neg,Complex.cosh]
  simp only [Complex.exp_add]
  ring

/-- `sec:logproof`. Algebraic kernel reduction for any parametrization of the boundary. -/
theorem mixC_boundary_of_sq (l : ℂ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (p : Columns k) {c u : ℝ} (hx : colSq p.1 = colSq p.2 + c - u)
    (hz : colDot p.1 p.2 ^ 2 = c * u) :
    mixC l v p = Complex.exp (l * colSq p.2 / 2) * KC l v c u := by
  have hs : c * u * v * (1-v) = (Real.sqrt v * Real.sqrt (1-v) * colDot p.1 p.2)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hv.1,Real.sq_sqrt (sub_nonneg.mpr hv.2),hz]
    ring
  rw [mixC_formula l hv,KC,hs,Real.sqrt_sq_eq_abs,
    show colSq p.1 - colSq p.2 = c - u by rw [hx]; ring, mul_assoc]
  rcases le_total 0 (Real.sqrt v * Real.sqrt (1-v) * colDot p.1 p.2) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Complex.ofReal_neg,mul_neg,Complex.cosh_neg]

/-- `sec:logproof`. Boundary formula for the complex sign average. -/
theorem mixC_boundary (l : ℂ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (p : Columns k) {c : ℝ} (hc : 0 < c)
    (hb : lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) = c) :
    mixC l v p = Complex.exp (l * colSq p.2 / 2) * KC l v c (U c p) :=
  mixC_boundary_of_sq l hv p (boundary_geometry p hc hb).1
    (by rw [U,mul_div_cancel₀ _ hc.ne'])

/-- `sec:logproof`. Boundary formula for the real sign average. -/
theorem mix_boundary (l : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (p : Columns k) {c : ℝ} (hc : 0 < c)
    (hb : lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) = c) :
    mix l v p = Real.exp (l * colSq p.2 / 2) * K l v c (U c p) := by
  apply Complex.ofReal_injective
  rw [mix_ofReal,Complex.ofReal_mul,K_ofReal,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_mul,mixC_boundary _ hv _ hc hb]

end CLRT.AngularMixture
