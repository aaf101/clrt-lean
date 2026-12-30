module

public import CLRT.UpperComplex
public import CLRT.AngularMomentDefs
public import CLRT.SectorRoots

/-! An analytic parametrization of the gain near angle zero, `eq:tiny-angle`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Complex
namespace CLRT.AngularMixture
open Upper
variable {k : ℕ}

/-- The two complex means on the fixed-length curve. -/
def curveGain (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (z : ℂ) : ℂ :=
  complexGain ψ φ (fun i => z * V i) (fun i => Complex.sqrt (1-z^2) * V i)

private theorem sqrt_close {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    0 < (1-z^2).re ∧ ‖Complex.sqrt (1-z^2) - 1‖ ≤ ‖z‖^2 := by
  have he : 0 < (1-z^2).re := by
    rw [sub_re, one_re]
    have h := Complex.re_le_norm (z^2)
    rw [norm_pow] at h
    nlinarith [norm_nonneg z]
  refine ⟨he,?_⟩
  let w := Complex.sqrt (1-z^2)
  have hw : 1 ≤ ‖w+1‖ := (show 1 ≤ (w+1).re by
    rw [add_re, one_re]
    exact le_add_of_nonneg_left (Sector.sqrt_right he).le).trans (Complex.re_le_norm _)
  have heq : (w-1)*(w+1) = -(z^2) := by
    rw [mul_comm, ← sq_sub_sq, one_pow]
    unfold w
    rw [Sector.sqrt_sq]
    ring
  calc
    _ ≤ ‖w-1‖ * ‖w+1‖ := le_mul_of_one_le_right (norm_nonneg _) hw
    _ = _ := by rw [← norm_mul, heq, norm_neg, norm_pow]

private def chart (z : ℂ) := Complex.sqrt (1-z^2) + I*z

private theorem chart_right {z : ℂ} (hz : ‖z‖ ≤ 1/2) : 0 < (chart z).re := by
  have h := (Complex.abs_re_le_norm _).trans (sqrt_close hz).2
  rw [sub_re, one_re] at h
  rw [chart, add_re, I_mul_re]
  nlinarith [(abs_le.mp h).1, (abs_le.mp (Complex.abs_im_le_norm z)).2, norm_nonneg z]

private theorem chart_inv {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    Complex.exp (-Complex.log (chart z)) = Complex.sqrt (1-z^2) - I*z := by
  have h : chart z ≠ 0 := fun he => (chart_right hz).ne' (by rw [he,zero_re])
  rw [Complex.exp_neg, Complex.exp_log h]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [chart, mul_comm, ← sq_sub_sq, mul_pow, I_sq, Sector.sqrt_sq]
  ring

private def curveEntire (ψ φ : Test (Columns k)) (V : Fin k → ℝ) (t : ℂ) :=
  complexGain ψ φ (fun i => (Complex.exp t - Complex.exp (-t)) / (2 * I) * V i)
    (fun i => (Complex.exp t + Complex.exp (-t)) / 2 * V i)

private theorem curve_eq (ψ φ : Test (Columns k)) (V : Fin k → ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1/2) : curveGain ψ φ V z = curveEntire ψ φ V (Complex.log (chart z)) := by
  have h : chart z ≠ 0 := fun he => (chart_right hz).ne' (by rw [he,zero_re])
  rw [curveEntire, Complex.exp_log h, chart_inv hz, chart, curveGain]
  have he : (Complex.sqrt (1-z^2) + I*z - (Complex.sqrt (1-z^2) - I*z))/(2*I) = z := by
    apply (div_eq_iff (by simp)).mpr
    ring
  rw [he, show (Complex.sqrt (1-z^2) + I*z + (Complex.sqrt (1-z^2) - I*z))/2 =
    Complex.sqrt (1-z^2) by ring]

theorem curveGain_analytic (ψ φ : Test (Columns k)) (V : Fin k → ℝ) :
    AnalyticOnNhd ℂ (curveGain ψ φ V) (ball 0 (1/2)) := by
  have he : Differentiable ℂ (curveEntire ψ φ V) :=
    by
      unfold curveEntire
      apply complexGain_entire <;> fun_prop
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hn : ‖z‖ ≤ 1/2 := (mem_ball_zero_iff.mp hz).le
  have hc : DifferentiableAt ℂ chart z := by
    have h : DifferentiableAt ℂ (fun t : ℂ => 1-t^2) z := by fun_prop
    exact (h.cpow_const (Or.inl (sqrt_close hn).1)).add (by fun_prop)
  have hd := (he _).comp z (hc.clog (Or.inl (chart_right hn)))
  exact hd.differentiableWithinAt.congr
    (fun w hw => curve_eq ψ φ V (mem_ball_zero_iff.mp hw).le) (curve_eq ψ φ V hn)

open scoped ComplexOrder in
theorem curveGain_signed (ψ φ : Test (Columns k)) (V : Fin k → ℝ) {v : ℝ}
    (hv : v ∈ Icc 0 1) :
    (curveGain ψ φ V (Real.sqrt v) + curveGain ψ φ V (-Real.sqrt v)) / 2 =
      ↑(signedGain ψ φ V v) := by
  have he : Complex.sqrt (1-(Real.sqrt v:ℂ)^2) = ↑(Real.sqrt (1-v)) := by
    rw [← ofReal_pow, Real.sq_sqrt hv.1, ← ofReal_one, ← ofReal_sub,
      Complex.sqrt_of_nonneg (by exact_mod_cast sub_nonneg.mpr hv.2), ofReal_re]
  rw [curveGain, curveGain, neg_sq, he, signedGain]
  push_cast
  rw [← complexGain_real, ← complexGain_real]
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_neg]

theorem Q_nonneg (V : Fin k → ℝ) : 0 ≤ Q V := by
  unfold Q colSq
  positivity

private theorem curve_bound (ψ φ : Test (Columns k)) (V : Fin k → ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1/2) :
    ‖curveGain ψ φ V z‖ ≤ Real.exp (2*Q V*‖z‖^2) := by
  have h₁ := sq_le_sq.mpr (show |z.im| ≤ |‖z‖| by simpa using Complex.abs_im_le_norm z)
  let w := Complex.sqrt (1-z^2)
  have h₂ : |w.im| ≤ ‖z‖ := by
    have he := (Complex.abs_im_le_norm _).trans (sqrt_close hz).2
    rw [sub_im, one_im, sub_zero] at he
    exact he.trans (by nlinarith [norm_nonneg z])
  refine (complexGain_bound ψ φ _ _).trans (Real.exp_le_exp.mpr ?_)
  simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
  change (colSq (z.im • V) + colSq (w.im • V))/2 ≤ _
  rw [colSq_smul, colSq_smul, Q]
  have h₃ : 0 ≤ colSq V := by unfold colSq; positivity
  have h₄ : w.im^2 ≤ ‖z‖^2 := sq_le_sq.mpr (by simpa using h₂)
  linarith [mul_le_mul_of_nonneg_right h₁ h₃, mul_le_mul_of_nonneg_right h₄ h₃]

/-- A common bound on a disk of squared radius proportional to 1/(1+Q). -/
theorem curveGain_disk (ψ φ : Test (Columns k)) (V : Fin k → ℝ) :
    ∃ r : ℝ, 0 < r ∧ 16*(1+Q V)*r^2 = 1 ∧
      AnalyticOnNhd ℂ (curveGain ψ φ V) (closedBall 0 r) ∧
      ∀ z ∈ closedBall (0:ℂ) r, ‖curveGain ψ φ V z‖ ≤ Real.exp 1 := by
  have hq := Q_nonneg V
  let r := Real.sqrt (16*(1+Q V))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he : 16*(1+Q V)*r^2 = 1 := by
    rw [show r^2 = (16*(1+Q V))⁻¹ from Real.sq_sqrt (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  have hl : r < 1/2 := by nlinarith [mul_nonneg hq (sq_nonneg r)]
  refine ⟨r,hr,he,(curveGain_analytic ψ φ V).mono (closedBall_subset_ball hl),?_⟩
  intro z hz
  have h := mem_closedBall_zero_iff.mp hz
  refine (curve_bound ψ φ V (h.trans hl.le)).trans (Real.exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hq
  nlinarith [mul_nonneg hq (sq_nonneg r),sq_nonneg r]

end CLRT.AngularMixture
