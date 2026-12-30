module

public import CLRT.FirstProfiles
public import CLRT.FirstDensity
public import CLRT.FirstLimit

/-!
# Which alternatives contribute to the first-order constant?

We integrate over the original structural coefficient distribution.
The contribution of the moving band `|a| ≤ H` can be analyzed on
the fixed interval `[-H,H]` after a local change of variables.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.FirstOrder
open Inversion

variable {w p : ℝ → ℝ} {C : Coordinates} {ε B H R : ℝ}

/-- The moving coefficient band in the discussion following `prop:firstorder`. -/
def fixedBand (C : Coordinates) (R H : ℝ) := {β : ℝ | |R*(coefficient C β).1| ≤ H}

private theorem band_scale (hd : DensityBand C w ε B p) (hR : 0 < R) (hu : H/R < ε)
    (A : ℝ → ℝ → ℝ) :
    R * (∫ β in fixedBand C R H, A (R*(coefficient C β).1) (R*(coefficient C β).2) * w β) =
      ∫ h in Icc (-H) H, A h (R * branch C (h/R)) * p (h/R) := by
  let F := fun x : ℝ × ℝ =>
    (Icc (-H) H).indicator (fun h => A h (R*x.2)) (R*x.1)
  have hs : fixedBand C R H ⊆ {β : ℝ | |(coefficient C β).1| < ε} := by
    intro β hβ
    change |R*(coefficient C β).1| ≤ H at hβ
    rw [abs_mul,abs_of_pos hR] at hβ
    exact lt_of_le_of_lt ((le_div_iff₀' hR).mpr hβ) hu
  have hm : MeasurableSet (fixedBand C R H) :=
    measurableSet_le
      (continuous_abs.measurable.comp (measurable_const.mul (coefficient_continuous C).measurable.fst))
      measurable_const
  have hc := hd.change F
  have he (β : ℝ) : F (coefficient C β) * w β =
      (fixedBand C R H).indicator
        (fun b => A (R*(coefficient C b).1) (R*(coefficient C b).2) * w b) β := by
    simp [F,Set.indicator,fixedBand,← abs_le,ite_mul]
  simp_rw [he] at hc
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs] at hc
  have h := Measure.integral_comp_div (fun s => F (s,branch C s)*p s) R
  rw [abs_of_pos hR, smul_eq_mul] at h
  rw [hc,← h,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp [F,Set.indicator,ite_mul,mul_div_cancel₀ _ hR.ne']

private theorem band_profile (hd : DensityBand C w ε B p)
    (A : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (hm : ∀ R : ℝ, Measurable fun h => A h (R*branch C (h/R)))
    (hb : ∀ h j, ‖A h j‖ ≤ 1)
    (hlim : ∀ h, Tendsto (fun R => A h (R*branch C (h/R))) atTop (𝓝 (F h))) (H : ℝ) :
    Tendsto (fun R => R * ∫ β in fixedBand C R H,
        A (R*(coefficient C β).1) (R*(coefficient C β).2) * w β)
      atTop (𝓝 (p 0 * ∫ h in Icc (-H) H, F h)) := by
  rw [← integral_const_mul]
  have ht : Tendsto (fun R => ∫ h in Icc (-H) H, A h (R*branch C (h/R))*p (h/R))
      atTop (𝓝 (∫ h in Icc (-H) H, p 0*F h)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun R => ((hm R).mul
        (hd.density.measurable.comp (measurable_id.div_const R))).aestronglyMeasurable
    · refine Eventually.of_forall fun R => ae_of_all _ fun h => ?_
      rw [norm_mul,Real.norm_eq_abs (p _),abs_of_nonneg (hd.density.bounded _).1]
      simpa only [one_mul] using mul_le_mul (hb h (R*branch C (h/R)))
        (hd.density.bounded (h/R)).2 (hd.density.bounded _).1 zero_le_one
    · exact integrableOn_const
    · refine ae_of_all _ fun h => ?_
      rw [mul_comm]
      exact (hlim h).mul (hd.density.continuous.tendsto.comp (tendsto_id.const_div_atTop h))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_div_atTop H).eventually (gt_mem_nhds hd.pos)] with R hR hU
  exact (band_scale hd hR hU A).symm

/-- Discussion of `prop:firstorder`. Probability mass in the band scaled
by the signal length. The constant is positive when the density at the null is. -/
theorem fixed_band_mass (C : Coordinates) (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hc : ContinuousAt w C.β₀) (hH : 0 < H) :
    Tendsto (fun R => R * ∫ β in fixedBand C R H, w β)
      atTop (𝓝 (2 * H * (|C.r₂/C.r₁| * w C.β₀))) := by
  obtain ⟨ε,B,p,hd⟩ := coefficient_density C hw hn hc
  have ht := band_profile hd (fun _ _ => 1) (fun _ => 1) (fun _ => measurable_const)
    (fun _ _ => (norm_one (α := ℝ)).le) (fun _ => tendsto_const_nhds) H
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,
    max_eq_left (by linarith),mul_one,hd.value] at ht
  simp only [one_mul] at ht
  convert ht using 2
  ring

/-- Discussion of `prop:firstorder`. The band's contribution to scaled
average type II error for the CLRT, including the average over directions. -/
theorem fixed_band_error (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates)
    (hw : Measurable w) (hn : ∀ β, 0 ≤ w β) (hc : ContinuousAt w C.β₀) (H : ℝ) :
    Tendsto (fun R => R * ∫ β in fixedBand C R H,
      profile (clrtLevel n hα).1 R (coefficient C β)*w β) atTop
      (𝓝 ((|C.r₂/C.r₁| * w C.β₀) * ∫ h in Icc (-H) H, miss (zStar hα) h)) := by
  obtain ⟨ε,B,p,hd⟩ := coefficient_density C hw hn hc
  rw [← hd.value]
  let φ := (clrtLevel n hα).1
  refine band_profile hd (fun h j => avgMiss φ (h,j)) (miss (zStar hα))
    (localMiss_meas C φ) ?_ ?_ H
  · intro h j
    rw [Real.norm_eq_abs, abs_of_nonneg (avgMiss_mem _ _).1]
    exact (avgMiss_mem _ _).2
  · intro h
    apply avg_limit 0 C φ
    intro u hu
    exact miss_limit (n+1) hα u hu h (b := fun R => R * branch C (h/R)) (branch_abs_atTop C h)

/-- Discussion of `prop:firstorder`. Increasing the band width recovers
the full first-order constant in the weighted average error. -/
theorem fixed_band_recovers {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (w : ℝ → ℝ) :
    Tendsto (fun H => (|C.r₂/C.r₁| * w C.β₀) * ∫ h in Icc (-H) H, miss (zStar hα) h)
      atTop (𝓝 (2 * zStar hα * (|C.r₂/C.r₁| * w C.β₀))) := by
  have hmono : Monotone (fun H : ℝ => Icc (-H) H) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have hu : (⋃ H : ℝ, Icc (-H) H) = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_iUnion.mpr ⟨|x|,neg_abs_le x,le_abs_self x⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc)
    hmono (miss_integrable (zStar hα)).integrableOn
  rw [hu,setIntegral_univ,integral_miss (zStar_spec hα).1.le] at ht
  rw [mul_comm (2 * zStar hα)]
  exact ht.const_mul _

private theorem band_eventually (C : Coordinates) (H : ℝ) {P : ℝ → Prop}
    (hp : ∀ᶠ β in 𝓝 C.β₀, P β) : ∀ᶠ R : ℝ in atTop, ∀ β ∈ fixedBand C R H, P β := by
  have ht : Tendsto (Band.inverse C) (𝓝 0) (𝓝 C.β₀) := by
    simpa only [Band.inverse_zero] using (Band.inverse_smooth C).continuousAt.tendsto
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp ((Band.chart C).and (ht.eventually hp))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_div_atTop H).eventually (gt_mem_nhds hδ)] with R hR hr
  intro β hβ
  change |R*(coefficient C β).1| ≤ H at hβ
  rw [abs_mul,abs_of_pos hR] at hβ
  have hd : dist (coefficient C β).1 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact lt_of_le_of_lt ((le_div_iff₀' hR).mpr hβ) hr
  obtain ⟨h,hp⟩ := hu hd
  rwa [(h.2.2 β rfl).2] at hp

private theorem axisNorm_continuous (C : Coordinates) : Continuous (axisNorm C) := by
  unfold axisNorm Coordinates.a Coordinates.b
  fun_prop

private theorem axisNorm_null (C : Coordinates) : axisNorm C C.β₀ = |C.r₂| := by
  simp [axisNorm,Coordinates.a,Coordinates.b,Real.sqrt_sq_eq_abs]

/-- Discussion of `prop:firstorder`. For a coefficient drawn at fixed signal
length `R`, first-stage strength is `R / axisNorm C β`. Its ratio to `R`
converges uniformly over the band. -/
theorem fixed_band_strength (C : Coordinates) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ β ∈ fixedBand C R H,
      |(R / axisNorm C β) / R - (1 / |C.r₂|)| < δ := by
  have ht : Tendsto (fun β => 1 / axisNorm C β) (𝓝 C.β₀) (𝓝 (1 / |C.r₂|)) := by
    rw [← axisNorm_null]
    exact tendsto_const_nhds.div (axisNorm_continuous C).continuousAt.tendsto
      (axisNorm_pos C _).ne'
  have hp := ht.eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [eventually_gt_atTop (0:ℝ),band_eventually C H hp] with R hR hr
  intro β hβ
  rw [show R / axisNorm C β / R = 1 / axisNorm C β by field_simp [hR.ne']]
  exact Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hr β hβ)

/-- Discussion of `prop:firstorder`. Every coefficient in the band is
within a fixed multiple of `1/R` of the null. -/
theorem fixed_band_coefficient (C : Coordinates) (hH : 0 < H) :
    ∀ᶠ R : ℝ in atTop, ∀ β ∈ fixedBand C R H,
      |β-C.β₀| ≤ (H * (|C.r₂|+1) / |C.r₁|) / R := by
  have hp : ∀ᶠ β in 𝓝 C.β₀, axisNorm C β < |C.r₂|+1 :=
    (axisNorm_continuous C).continuousAt.eventually
      (gt_mem_nhds (by rw [axisNorm_null]; exact lt_add_one _))
  filter_upwards [eventually_gt_atTop (0:ℝ),band_eventually C H hp] with R hR hr
  intro β hβ
  have hu := (hr β hβ).le
  have hv := axisNorm_pos C β
  change |R*(coefficient C β).1| ≤ H at hβ
  simp only [coefficient,Coordinates.a,one_mul,abs_mul,abs_div,abs_of_pos hR,abs_of_pos hv,
    ← mul_div_assoc,div_le_iff₀ hv] at hβ
  rw [le_div_iff₀ hR,le_div_iff₀ (abs_pos.mpr C.hr₁)]
  calc
    _ = R * (|C.r₁| * |β-C.β₀|) := by ring
    _ ≤ _ := hβ.trans (mul_le_mul_of_nonneg_left hu hH.le)

end CLRT.FirstOrder
