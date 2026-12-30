module

public import CLRT.GainTailWeight

/-! Pulling an integrable gain back to the small-angle chart. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

private theorem square_sub {v₀ x : ℝ} (hv : v₀ ∈ Ioc (0:ℝ) v)
    (hx : x ∈ Ioo (0:ℝ) (Real.sqrt v₀)) : x^2 ∈ Ioc (0:ℝ) v := by
  have hu := (sq_lt_sq₀ hx.1.le (Real.sqrt_nonneg _)).mpr hx.2
  rw [Real.sq_sqrt hv.1.le] at hu
  exact ⟨sq_pos_of_pos hx.1, hu.le.trans hv.2⟩

private theorem square_slice {v₀ : ℝ} (hv : v₀ ∈ Ioc (0:ℝ) v)
    {G F : ℝ → ℝ} (hi : IntegrableOn F (Ioc 0 v))
    (hb : ∀ x ∈ Ioo (0:ℝ) (Real.sqrt v₀), ‖G x‖ ≤ 2*x*‖F (x^2)‖) :
    (∫ x in Ioo 0 (Real.sqrt v₀), ‖G x‖) ≤ ∫ x in Ioc 0 v, ‖F x‖ := by
  let E := Ioo (0:ℝ) (Real.sqrt v₀)
  let g := fun x : ℝ => x^2
  have hg : g '' E ⊆ Ioc 0 v := image_subset_iff.mpr fun _ hx => square_sub hv hx
  have hd : ∀ x ∈ E, HasDerivWithinAt g (2*x) E x := by
    intro x _
    simpa [g] using ((hasDerivAt_id' x).fun_pow 2).hasDerivWithinAt (s := E)
  have hm : StrictMonoOn g E := fun _ hx _ hy hxy => (sq_lt_sq₀ hx.1.le hy.1.le).mpr hxy
  have ht := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hm.injOn
    (fun x => ‖F x‖)).mp (IntegrableOn.mono_set hi.norm hg)
  refine le_trans ?_ (setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => @hg _))
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injOn]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ht ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hx.1)] using hb x hx

private theorem density_slice_le {τ φ : Test (Columns k)} (W : Fin k → ℝ) {c σ x : ℝ}
    (hs : σ ≤ 0) (hx : 0 < x) (hu : x^2 ≤ 1) :
    ‖angularDensity τ φ c (W,x)‖ ≤ 2*x*‖realGain τ φ σ (2*c) (W,x^2)‖ := by
  have hr : 1 ≤ (x^2)^σ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (sq_pos_of_pos hx) hu hs
  have he : c*colSq W = 2*c*Q W := by unfold Q; ring
  simp only [angularDensity, realGain, gainFactor, norm_mul, norm_div, he,
    Real.norm_of_nonneg (sq_nonneg x), Real.norm_of_nonneg (zero_le_one.trans hr)]
  set A := ‖signedGain τ φ W (x^2)‖
  set B := ‖Real.exp (2*c*Q W)‖
  have hn : 0 ≤ A := norm_nonneg _
  calc
    A * B = x^2 * (A / x^2 * 1 * B) := by field_simp
    _ ≤ _ := mul_le_mul (by nlinarith)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (norm_nonneg _))
      (by positivity) (by positivity)

private theorem square_integrable {G F : (Fin k → ℝ) × ℝ → ℝ} {v₀ : ℝ}
    (hv : v₀ ∈ Ioc (0:ℝ) v) (hc : Continuous G)
    (hi : Integrable F (gainLaw k v))
    (hb : ∀ W, ∀ x ∈ Ioo (0:ℝ) (Real.sqrt v₀), ‖G (W,x)‖ ≤ 2*x*‖F (W,x^2)‖) :
    Integrable G (angularMeasure k v₀) := by
  unfold gainLaw at hi
  unfold angularMeasure
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun W => ?_
    have ha : Continuous (fun x : ℝ => G (W,x)) := by fun_prop
    exact (ha.integrableOn_Icc (a := 0) (b := Real.sqrt v₀)).mono_set Ioo_subset_Icc_self
  · refine hi.norm.integral_prod_left.mono' hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hi.prod_right_ae] with W hW
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact square_slice hv hW (hb W)

/-- `sec:logproof`. Absolute convergence of the gain side at a real parameter
implies every strictly smaller exponential moment on the angular chart. -/
theorem Profile.angular_integrable (h : Profile V s f ν v b M N K) (ht : (t:ℂ) ∈ V)
    (hw : Rates.feasible C n hα ψ)
    (hi : Integrable (fun p => gainSide ψ (FirstOrder.clrtLevel n hα).1 s K p t)
      (gainLaw (n+2) v)) {v₀ c : ℝ} (hv : v₀ ∈ Ioc (0:ℝ) v) (hc : 2*c < (f t).re) :
    Integrable (angularDensity ψ (FirstOrder.clrtLevel n hα).1 c) (angularMeasure (n+2) v₀) := by
  refine square_integrable hv (angularDensity_continuous _ _ _)
    (h.realGain_integrable ht hw hi hc) ?_
  intro W x hx
  exact density_slice_le W (h.strip_s _ ht).2.le hx.1 ((square_sub hv hx).2.trans h.angle.2.le)

end CLRT.ABC
