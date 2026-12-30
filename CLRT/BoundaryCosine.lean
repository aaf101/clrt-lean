module

public import CLRT.BoundaryCosineDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace CLRT

private theorem first_two_average (n : ℕ) (s v : ℝ) :
    (∫ u, Real.exp (s * u 0 + v * u 1) ∂directions (n+2)) =
      sphereF (0 : Fin (n+2)) (s^2 + v^2) := by
  let y : Fin (n+2) → ℝ := Fin.cons s (Fin.cons v (0 : Fin n → ℝ))
  have h : colSq y = s^2 + v^2 := by
    simp [colSq, y, Fin.sum_univ_succ]
  rw [← h, ← direction_average]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [colDot, y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [mul_comm s, mul_comm v]
  rfl

private theorem coord_bound_ae {k : ℕ} (i : Fin k) :
    ∀ᵐ u ∂directions k, |u i| ≤ 1 := by
  filter_upwards [directions_unit i] with u hu
  have he : (u i)^2 ≤ 1 := (Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hu
  nlinarith [sq_abs (u i)]

private def tiltedExp (n : ℕ) (v : ℝ) (z : ℂ) (u : Fin (n+2) → ℝ) : ℂ :=
  Complex.exp (z * (u 0 : ℂ) + ((v * u 1 : ℝ) : ℂ))

private theorem tiltedExp_bound {n : ℕ} (v : ℝ) (z : ℂ) {u : Fin (n+2) → ℝ}
    (h₀ : |u 0| ≤ 1) (h₁ : |u 1| ≤ 1) :
    ‖tiltedExp n v z u‖ ≤ Real.exp (‖z‖ + |v|) := by
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [Real.exp_le_exp]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) h₀)
    (mul_le_of_le_one_right (abs_nonneg _) h₁)

private theorem tiltedExp_integrable (n : ℕ) (v : ℝ) (z : ℂ) :
    Integrable (tiltedExp n v z) (directions (n+2)) := by
  have hm : Measurable (tiltedExp n v z) := by unfold tiltedExp; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (‖z‖ + |v|)) ?_
  filter_upwards [coord_bound_ae 0, coord_bound_ae 1] with u h₀ h₁
  exact tiltedExp_bound v z h₀ h₁

private theorem tiltedExp_deriv (n : ℕ) (v : ℝ) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ u, tiltedExp n v z u ∂directions (n+2))
      (∫ u, tiltedExp n v z₀ u * (u 0 : ℂ) ∂directions (n+2)) z₀ := by
  let D (z : ℂ) (u : Fin (n+2) → ℝ) := tiltedExp n v z u * (u 0 : ℂ)
  have hm : Measurable (D z₀) := by unfold D tiltedExp; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tiltedExp n v) (F' := D) (ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (tiltedExp_integrable n v z).aestronglyMeasurable)
    (tiltedExp_integrable n v z₀) hm.aestronglyMeasurable ?_
    (integrable_const (Real.exp (‖z₀‖ + 1 + |v|))) ?_).2
  · filter_upwards [coord_bound_ae 0, coord_bound_ae 1] with u h₀ h₁
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (norm_nonneg _) h₀).trans
    apply (tiltedExp_bound v z h₀ h₁).trans
    rw [Real.exp_le_exp]
    linarith only [norm_sub_norm_le z z₀, hz]
  · refine ae_of_all _ fun u z _ => ?_
    simpa only [D, tiltedExp, Function.comp_def, one_mul] using
      (((hasDerivAt_id' z).mul_const (u 0 : ℂ)).add_const ((v*u 1:ℝ):ℂ)).cexp

/-- `sec:escape`, Appendix B.2. Continue the spherical average in the
first coordinate, holding the second coefficient fixed and real. -/
theorem sphereEntire_two_axes (n : ℕ) (z : ℂ) (v : ℝ) :
    sphereEntire (n+2) (z^2 + (v:ℂ)^2) =
      ∫ u, Complex.exp (z * (u 0 : ℂ) + ((v * u 1 : ℝ) : ℂ)) ∂directions (n+2) := by
  let g := fun w : ℂ => sphereEntire (n+2) (w^2 + (v:ℂ)^2)
  let f := fun w : ℂ => ∫ u, tiltedExp n v w u ∂directions (n+2)
  have hg : Differentiable ℂ g := by
    have h : Differentiable ℂ (sphereEntire (n+2)) :=
      fun w => (sphereEntire_hasDerivAt 0 w).differentiableAt
    exact h.comp (show Differentiable ℂ (fun w : ℂ => w^2 + (v:ℂ)^2) by fun_prop)
  have hf : Differentiable ℂ f := fun w => (tiltedExp_deriv n v w).differentiableAt
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have he : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), g w = f w := by
    intro hne
    obtain ⟨x, hx⟩ := (ht.eventually hne).exists
    apply hx
    unfold g f
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      sphereEntire_real (0 : Fin (n+2)) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← first_two_average, ← integral_complex_ofReal]
    simp only [tiltedExp, Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_mul]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun w _ => hg.analyticAt w)
    (fun w _ => hf.analyticAt w) isPreconnected_univ (mem_univ 0) he (mem_univ z)

/-- `sec:escape`. The real part at an imaginary first coordinate gives
the cosine transform used to differentiate the boundary comparison. -/
theorem sphereReal_cosine (n : ℕ) (t v : ℝ) :
    sphereReal (n+2) (v^2 - t^2) =
      ∫ u, Real.cos (t * u 0) * Real.exp (v * u 1) ∂directions (n+2) := by
  let z : ℂ := t * Complex.I
  have he : ((v^2-t^2:ℝ):ℂ) = z^2+(v:ℂ)^2 := by
    unfold z
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, mul_pow, Complex.I_sq]
    ring
  rw [sphereReal, he, sphereEntire_two_axes]
  change RCLike.re (∫ u, tiltedExp n v z u ∂directions (n+2)) = _
  rw [← integral_re (tiltedExp_integrable n v z)]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change (tiltedExp n v z u).re = _
  unfold tiltedExp z
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, mul_comm]

private theorem exp_coord_bound (v u : ℝ) (hu : |u| ≤ 1) :
    Real.exp (v*u) ≤ Real.exp |v| := by
  rw [Real.exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

private theorem integrable_cos_exp (n : ℕ) (s t v : ℝ) :
    Integrable (fun u => Real.cos (s * u 0) * Real.cos (t * u 0) * Real.exp (v * u 1))
      (directions (n+2)) := by
  refine Integrable.of_bound (by fun_prop) (Real.exp |v|) ?_
  filter_upwards [coord_bound_ae 1] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _))).trans
      (exp_coord_bound v _ hu)

private theorem mean_cosines (n : ℕ) (s t v : ℝ) :
    (sphereReal (n+2) (v^2 - (s-t)^2) + sphereReal (n+2) (v^2 - (s+t)^2)) / 2 =
    ∫ u, Real.cos (s * u 0) * Real.cos (t * u 0) * Real.exp (v * u 1)
      ∂directions (n+2) := by
  have hi (w : ℝ) :
      Integrable (fun u => Real.cos (w * u 0) * Real.exp (v * u 1)) (directions (n+2)) := by
    simpa only [zero_mul, Real.cos_zero, one_mul] using integrable_cos_exp n 0 w v
  rw [sphereReal_cosine, sphereReal_cosine, ← integral_add (hi _) (hi _), ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  ring

/-- Appendix B.2 of `sec:escape`. On the acceptance boundary the two
arguments of the spherical transform yield a product of cosines. -/
theorem kernel_cosine (n : ℕ) (a b q c r : ℝ) (hc : 0 ≤ c) (hX : 0 ≤ q+c) :
    kernel (sphereReal (n+2)) a b (q+c-r^2) (Real.sqrt c * r) q =
    ∫ u, Real.cos (a*r * u 0) * Real.cos (b * Real.sqrt c * u 0) *
      Real.exp (Real.sqrt (a^2+b^2) * Real.sqrt (q+c) * u 1) ∂directions (n+2) := by
  rw [← mean_cosines, kernel, mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt hX, sub_sq, add_sq, mul_pow b, Real.sq_sqrt hc]
  ring_nf

private theorem cosine_sinc (a t : ℝ) (ha : a ≠ 0) :
    (Real.cos (a*t) - 1) / a^2 = -t^2 / 2 * Real.sinc (a*t/2)^2 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero ha ht) two_ne_zero), div_pow,
    Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  field_simp
  ring

private theorem boundaryB_ne_zero (n : ℕ) (a b x z q : ℝ) (ha : a ≠ 0) :
    boundaryB (n+2) a b x z q =
      (kernel (sphereReal (n+2)) a b x z q - sphereReal (n+2) (b^2*q)) / a^2 := by
  have h₂ : Continuous (sphereReal (n+2+2+2)) := continuous_iff_continuousAt.mpr
    fun w => (sphereReal_derivative ⟨0, by omega⟩ w).continuousAt
  exact (kernel_taylor_real (sphereReal_derivative (0 : Fin (n+2)))
    (fun y => (sphereReal_derivative (0 : Fin (n+2+2)) y).div_const (2 * (↑(n+2):ℝ)))
    ((h₂.div_const _).div_const _) ha b x z q).symm

private def integrand (n : ℕ) (a b q c r : ℝ) (u : Fin (n+2) → ℝ) :=
  (-(r*u 0)^2 / 2 * Real.sinc (a*(r*u 0)/2)^2) * Real.cos (b*Real.sqrt c*u 0) *
    Real.exp (Real.sqrt (a^2+b^2) * Real.sqrt (q+c)*u 1)

private theorem boundary_cosine_ne_zero (n : ℕ) (a b q c r : ℝ)
    (hc : 0 ≤ c) (hX : 0 ≤ q+c) (ha : a ≠ 0) :
    boundaryB (n+2) a b (q+c-r^2) (Real.sqrt c*r) q - boundaryB (n+2) a b (q+c) 0 q =
      ∫ u, integrand n a b q c r u ∂directions (n+2) := by
  have h₀ := kernel_cosine n a b q c 0 hc hX
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero] at h₀
  rw [boundaryB_ne_zero _ _ _ _ _ _ ha, boundaryB_ne_zero _ _ _ _ _ _ ha,
    ← sub_div, sub_sub_sub_cancel_right, kernel_cosine _ _ _ _ _ _ hc hX, h₀,
    ← integral_sub (integrable_cos_exp n _ _ _) (integrable_cos_exp n _ _ _),
    ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [integrand, ← cosine_sinc a _ ha, mul_assoc a r, zero_mul, Real.cos_zero]
  ring

private theorem integrand_bound (n : ℕ) (a b q c r : ℝ) :
    ∀ᵐ u ∂directions (n+2), ‖integrand n a b q c r u‖ ≤
      r^2 / 2 * Real.exp (Real.sqrt (a^2+b^2) * Real.sqrt (q+c)) := by
  filter_upwards [coord_bound_ae 0, coord_bound_ae 1] with u h₀ h₁
  unfold integrand
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_neg, abs_two,
    abs_pow, abs_pow, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    apply (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))).trans
    rw [mul_pow, sq_abs]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) h₀)) two_pos.le
  · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (abs_le.mp h₁).2)

private theorem integrand_cont (n : ℕ) (b q c r : ℝ) :
    ContinuousAt (fun a => ∫ u, integrand n a b q c r u ∂directions (n+2)) 0 := by
  have hs := Real.continuous_sinc
  apply continuousAt_of_dominated (bound := fun _ =>
    r^2 / 2 * Real.exp (Real.sqrt (1+b^2) * Real.sqrt (q+c)))
  · refine Eventually.of_forall fun a => Continuous.aestronglyMeasurable ?_
    unfold integrand
    fun_prop
  · filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with a ha
    filter_upwards [integrand_bound n a b q c r] with u hu
    apply hu.trans
    gcongr
    nlinarith [ha.1, ha.2]
  · exact integrable_const _
  · refine ae_of_all _ fun u => ?_
    unfold integrand
    fun_prop

/-- `sec:escape`, Appendix B.2. The spherical kernel difference on the
acceptance boundary has a cosine representation at every real a,
including the axis. The sinc factor writes (cos(a t) − 1)/a² as
−t² sinc²(a t/2)/2 with the continuous value at a = 0. -/
theorem boundary_cosine (n : ℕ) (a b q c r : ℝ) (hc : 0 ≤ c) (hX : 0 ≤ q+c) :
    boundaryB (n+2) a b (q+c-r^2) (Real.sqrt c*r) q - boundaryB (n+2) a b (q+c) 0 q =
      ∫ u, (-(r*u 0)^2 / 2 * Real.sinc (a*(r*u 0)/2)^2) *
        Real.cos (b*Real.sqrt c*u 0) *
        Real.exp (Real.sqrt (a^2+b^2) * Real.sqrt (q+c)*u 1) ∂directions (n+2) := by
  by_cases ha : a = 0
  · subst a
    have hb (x z : ℝ) : Continuous (fun w => boundaryB (n+2) w b x z q) :=
      (continuous_boundaryB (n+2)).comp
        (show Continuous (fun w : ℝ => (w,b,x,z,q)) by fun_prop)
    let L := fun a => boundaryB (n+2) a b (q+c-r^2) (Real.sqrt c*r) q -
      boundaryB (n+2) a b (q+c) 0 q
    have hl : Continuous L := (hb _ _).sub (hb _ _)
    have ht : Tendsto L (𝓝[≠] (0:ℝ)) (𝓝 (L 0)) :=
      (hl.tendsto 0).mono_left nhdsWithin_le_nhds
    have hr := (integrand_cont n b q c r).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    refine tendsto_nhds_unique (ht.congr' ?_) hr
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact boundary_cosine_ne_zero _ _ _ _ _ _ hc hX hx
  · exact boundary_cosine_ne_zero _ _ _ _ _ _ hc hX ha

end CLRT
