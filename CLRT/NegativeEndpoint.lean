module

public import CLRT.NegativeEndpointDef

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT
open Scale (Quadrant G)

namespace Endpoint

private theorem exp_close {z : ℂ} (h : ‖z‖ ≤ 1/4) : 1/2 ≤ (Complex.exp z).re := by
  have hs := Complex.norm_exp_sub_one_le (x := z) (by linarith)
  have hr := (Complex.abs_re_le_norm (Complex.exp z - 1)).trans hs
  rw [Complex.sub_re, Complex.one_re] at hr
  linarith only [h, (abs_le.mp hr).1]

private theorem near_bound (n : ℕ) (r : ℝ) (w : ℂ) {p : Point n}
    (h₁ : |p.2 1| ≤ 1) (h : ‖w‖ * R p.1 ≤ 1/4) :
    (p.2 0)^2 / 2 ≤ (integrand n (r * Complex.I) w p).re := by
  have he := exp_close ((coord_norm w (R_nonneg p.1) h₁).trans h)
  have hcos : Complex.cos ((r:ℂ) * Complex.I * ((p.1.2:ℝ):ℂ) * (p.2 0:ℂ)) =
      (Real.cosh (r * (p.1.2:ℝ) * p.2 0) : ℂ) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.cos_mul_I]
    ring_nf
  rw [integrand, hcos, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sq_nonneg _) (by linarith [Real.one_le_cosh (r * (p.1.2:ℝ) * p.2 0)])))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_cosh _))
    (by norm_num)

private theorem far_bound (n : ℕ) (r : ℝ) (w : ℂ) {τ : ℝ}
    (hs : (|r| + ‖w‖) * ‖w‖ ≤ τ/8) {p : Point n}
    (h₀ : |p.2 0| ≤ 1) (h₁ : |p.2 1| ≤ 1) (h : 1/4 < ‖w‖ * R p.1) :
    ‖integrand n (r * Complex.I) w p‖ ≤ G τ p.1 := by
  refine (integrand_bound n _ _ h₀ h₁).trans ?_
  rw [G, ← R_sq, Real.exp_le_exp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have ha : |r| + ‖w‖ ≤ τ / 2 * R p.1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (R_nonneg p.1),
      mul_le_mul_of_nonneg_left h.le (show 0 ≤ |r| + ‖w‖ by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (R_nonneg p.1)]

private def error (n : ℕ) (τ : ℝ) (w : ℂ) (p : Point n) : ℝ :=
  if ‖w‖ * R p.1 ≤ 1/4 then 0 else 2 * G τ p.1

private theorem endpoint_bound (n : ℕ) (r : ℝ) (w : ℂ) {τ : ℝ} (hτ : 0 < τ)
    (hs : (|r| + ‖w‖) * ‖w‖ ≤ τ/8) {p : Point n}
    (h₀ : |p.2 0| ≤ 1) (h₁ : |p.2 1| ≤ 1) :
    (p.2 0)^2 / 2 ≤ (integrand n (r * Complex.I) w p).re + error n τ w p := by
  by_cases h : ‖w‖ * R p.1 ≤ 1/4
  · simp only [error, h, ite_true, add_zero]
    exact near_bound n r w h₁ h
  simp only [error, h, ite_false]
  have hb := (Complex.abs_re_le_norm _).trans (far_bound n r w hs h₀ h₁ (lt_of_not_ge h))
  have hg : 1 ≤ G τ p.1 := Real.one_le_exp_iff.mpr (by positivity)
  have hu : (p.2 0)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h₀
  linarith only [(abs_le.mp hb).1, hg, hu]

variable {P : ProbabilityMeasure Quadrant} {τ C : ℝ}

private theorem error_measurable (n : ℕ) (τ : ℝ) (w : ℂ) :
    Measurable (error n τ w) := by
  unfold error G R
  refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const ?_ <;> fun_prop

private theorem error_bound (n : ℕ) (τ : ℝ) (w : ℂ) (p : Point n) :
    ‖error n τ w p‖ ≤ 2 * G τ p.1 := by
  have hp : 0 ≤ G τ p.1 := (Real.exp_pos _).le
  unfold error
  split
  · rw [norm_zero]
    positivity
  · exact (Real.norm_of_nonneg (by positivity : 0 ≤ 2 * G τ p.1)).le

private theorem error_integrable (n : ℕ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (w : ℂ) : Integrable (error n τ w) (law n P) :=
  (((G_integrable hi).comp_fst (directions (n+2))).const_mul (2:ℝ)).mono'
    (error_measurable n τ w).aestronglyMeasurable (ae_of_all _ (error_bound n τ w))

private theorem error_limit (n : ℕ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {w : ℕ → ℂ} (hw : Tendsto (fun j => ‖w j‖) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ p, error n τ (w j) p ∂law n P) atTop (𝓝 0) := by
  rw [← integral_zero (α := Point n) (G := ℝ) (μ := law n P)]
  refine tendsto_integral_of_dominated_convergence (fun p => 2 * G τ p.1)
    (fun j => (error_measurable n τ (w j)).aestronglyMeasurable)
    (((G_integrable hi).comp_fst (directions (n+2))).const_mul (2:ℝ))
    (fun j => ae_of_all _ (error_bound n τ (w j))) ?_
  refine ae_of_all _ fun p => tendsto_const_nhds.congr' ?_
  have ht := hw.mul_const (R p.1)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with j hj
  simp only [error, le_of_lt hj, ite_true]

private theorem base_pos (n : ℕ) (P : ProbabilityMeasure Quadrant) :
    0 < ∫ p, (p.2 0)^2 / 2 ∂law n P := by
  rw [law, integral_div, integral_fun_snd (fun u : Fin (n+2) → ℝ => (u 0)^2),
    probReal_univ, one_smul]
  change 0 < sphereMoment (0:Fin (n+2)) 1 / 2
  rw [sphere_even_moment]
  simp only [rising, Finset.prod_range_one, Nat.cast_zero, add_zero]
  positivity

private theorem integral_bound (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    (r : ℝ) (w : ℂ) (hs : (|r| + ‖w‖) * ‖w‖ ≤ τ/8) :
    (∫ p, (p.2 0)^2 / 2 ∂law n P) ≤
      (Tcomplex n P (r * Complex.I) w).re + (∫ p, error n τ w p ∂law n P) := by
  have hi' := integrand_integrable n hτ hi (r * Complex.I) w
  have hb : Integrable (fun p => (p.2 0)^2 / 2) (law n P) := by
    apply Integrable.of_bound (by fun_prop) (1/2)
    filter_upwards [coord_ae n P 0] with p hp
    rw [Real.norm_eq_abs, abs_div, abs_two, abs_pow]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hp) two_pos.le
  have he : (Tcomplex n P (r * Complex.I) w).re =
      ∫ p, RCLike.re (integrand n (r * Complex.I) w p) ∂law n P := (integral_re hi').symm
  rw [he, ← integral_add hi'.re (error_integrable n hi w)]
  apply integral_mono_ae hb (hi'.re.add (error_integrable _ hi _))
  filter_upwards [coord_ae n P 0, coord_ae n P 1] with p h₀ h₁
  exact endpoint_bound n r w hτ hs h₀ h₁

/-- `lem:exact`, Appendix B.1. Along any candidate continuation to
negative c = −r² with |r| ‖w‖ → 0 and w → 0, the real part of the
transform is eventually strictly positive. -/
theorem eventually_positive (n : ℕ) (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C)
    {r : ℕ → ℝ} {w : ℕ → ℂ}
    (hw : Tendsto (fun j => ‖w j‖) atTop (𝓝 0))
    (hrw : Tendsto (fun j => r j * ‖w j‖) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, 0 < (Tcomplex n P (r j * Complex.I) (w j)).re := by
  have hh : Tendsto (fun j => (|r j| + ‖w j‖) * ‖w j‖) atTop (𝓝 0) := by
    simpa only [abs_mul, abs_zero, abs_of_nonneg (norm_nonneg _), zero_mul, add_zero,
      add_mul] using hrw.abs.add (hw.mul hw)
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < τ/8 by positivity)),
    (error_limit n hi hw).eventually (gt_mem_nhds (base_pos n P))] with j hj hj'
  have h := integral_bound n hτ hi (r j) (w j) hj.le
  linarith only [h, hj']

end Endpoint

/-- The endpoint contradiction in `lem:exact`. No sequence with the
continuation's terminal growth conditions can consist of zeros of T₀. -/
theorem no_negative_zeros (n : ℕ) {P : ProbabilityMeasure Quadrant} {τ C : ℝ} (hτ : 0 < τ)
    (hi : (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C) :
    ¬ ∃ (r : ℕ → ℝ) (w : ℕ → ℂ), Tendsto r atTop atTop ∧
      Tendsto (fun j => ‖w j‖) atTop (𝓝 0) ∧
      Tendsto (fun j => r j * ‖w j‖) atTop (𝓝 0) ∧
      ∀ j, Tcomplex n P (r j * Complex.I) (w j) = 0 := by
  rintro ⟨r,w,_,hw,hrw,hz⟩
  obtain ⟨j,hj⟩ := (Endpoint.eventually_positive n hτ hi hw hrw).exists
  rw [hz, Complex.zero_re] at hj
  exact lt_irrefl _ hj

end CLRT
