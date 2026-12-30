module

public import CLRT.TinyAnglePolynomial
public import CLRT.SingularitySeries

/-! The scale-dependent Taylor estimate in Appendix J.6, `sec:logproof`.
The product norm on the second mean and the ratio of the two shifts
gives a cube in dimension k+1. Expand its integral in the scalar radius.
This uses one polynomial estimate, independently of the dimension. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace CLRT.Upper
open AngularMixture Singularity

private def scaledSeries (f : ℂ → ℂ) (m : ℕ) (r : ℝ) (i : Fin m) : ℂ :=
  coeff f 0 i * (r : ℂ)^i.val

private theorem rem_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ}
    (hB : 0 < B) (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ B)
    (m : ℕ) {r y : ℝ} (hry : |r*y| ≤ 1/2) :
    ‖f (r*y:ℝ) - anglePoly (scaledSeries f m r) y‖ ≤ 2*B*|r*y|^m := by
  have ha : AnalyticOnNhd ℂ f (closedBall 0 1) :=
    fun x _ => hf.differentiableOn.analyticOnNhd isOpen_univ x (mem_univ x)
  let z := ((r*y:ℝ):ℂ)
  have hz : ‖z‖ = |r*y| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  have hs : HasSum (fun i => coeff f 0 i * z^i) (f z) := by
    simpa using coeff_series ha (mem_ball_zero_iff.mpr
      (show ‖z‖ < 1 by rw [hz]; linarith))
  have hp : anglePoly (scaledSeries f m r) y =
      ∑ i ∈ Finset.range m, coeff f 0 i * z^i := by
    rw [Finset.sum_range]
    simp only [anglePoly, scaledSeries, z, Complex.ofReal_mul, mul_pow, mul_assoc]
  rw [hp]
  have ht := (hasSum_nat_add_iff' m).mpr hs
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg (r*y))
    (by linarith)).mul_left (B*|r*y|^m)
  refine (ht.norm_le_of_bounded hg ?_).trans ?_
  · intro i
    rw [norm_mul,norm_pow,hz]
    refine (mul_le_mul_of_nonneg_right (coeff_bound zero_lt_one ha hb _) (by positivity)).trans_eq ?_
    rw [one_pow,div_one,pow_add]
    ring
  · have hinv : (1-|r*y|)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-|r*y|)]
      linarith
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)

private theorem interval_le {m k : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {B H Δ : ℝ} (hB : 0 < B) (hb : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ B)
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, t^k * ‖f t‖ ≤ H) (hΔ : Δ ∈ Ioc (0:ℝ) 1) :
    (∫ y in (1:ℝ)..2, ‖anglePoly (scaledSeries f m (Δ/4)) y‖) ≤
      4^k * (H / Δ^k) + 2*B*Δ^m := by
  have hd := hΔ.1
  have hc : Continuous (fun y => ‖anglePoly (scaledSeries f m (Δ/4)) y‖) := by
    unfold anglePoly
    fun_prop
  have he (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) :
      ‖anglePoly (scaledSeries f m (Δ/4)) y‖ ≤ 4^k * (H / Δ^k) + 2*B*Δ^m := by
    have hy₁ := (mul_le_mul_of_nonneg_left hy.1 (by positivity : 0 ≤ Δ/4))
    have hy₂ := (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ Δ/4))
    have ht : Δ/4 ≤ Δ/4*y := by linarith
    have hpos : 0 < Δ/4*y := by linarith
    have hmul : (Δ/4)^k * ‖f (Δ/4*y:ℝ)‖ ≤ H :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht k) (norm_nonneg _)).trans
        (hs _ ⟨hpos,by linarith [hΔ.2]⟩)
    have hf' : ‖f (Δ/4*y:ℝ)‖ ≤ 4^k * (H/Δ^k) := by
      apply ((le_div_iff₀' (show 0 < (Δ/4)^k by positivity)).mpr hmul).trans_eq
      rw [div_pow]
      field_simp
    have habs : |Δ/4*y| ≤ 1/2 := by rw [abs_of_pos hpos]; linarith [hΔ.2]
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add hf'
      ((rem_le hf hB hb m habs).trans ?_))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_of_pos hpos]
    linarith
  refine (intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2)
    (hc.intervalIntegrable _ _) intervalIntegrable_const he).trans_eq ?_
  rw [intervalIntegral.integral_const]
  norm_num

/-- Taylor interpolation for an averaged profile with k scale factors.
The constant is independent of the radius, the signal and the profile. -/
theorem cube_taylor (m k : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ}, Differentiable ℂ f →
      ∀ {B H : ℝ}, 0 < B → 0 ≤ H →
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ B) →
      (∀ t ∈ Ioc (0:ℝ) 1, t^k * ‖f t‖ ≤ H) →
      ∀ Δ ∈ Ioc (0:ℝ) 1, ‖f 0‖ ≤ C * (H / Δ^k + B*Δ^m) := by
  obtain ⟨M,hM,h⟩ := anglePoly_bound m
  refine ⟨M*(4^k+2),by positivity,?_⟩
  intro f hf B H hB hH hb hs Δ hΔ
  have hd := hΔ.1
  have hz := rem_le hf hB hb m (r:=Δ/4) (y:=0) (by norm_num)
  simp only [mul_zero,Complex.ofReal_zero,abs_zero,zero_pow hm.ne'] at hz
  rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))]
  refine (h _ 0 (by simp)).trans ((mul_le_mul_of_nonneg_left
    (interval_le hf hB hb hs hΔ) hM.le).trans ?_)
  have h₁ : 0 ≤ 4^k * B * Δ^m := by positivity
  have h₂ : 0 ≤ H / Δ^k := by positivity
  rw [mul_assoc M (4^k+2)]
  apply mul_le_mul_of_nonneg_left _ hM.le
  linarith only [h₁,h₂]

end CLRT.Upper
