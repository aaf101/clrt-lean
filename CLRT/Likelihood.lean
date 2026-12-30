module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The one-instrument comparison

For `eq:experiment` in dimension one, absorb the common sign into the two
means. The proof of `thm:main` uses a *single* null and two alternatives.
We prove strict mixture loss for any randomized competitor of no greater
size at that null, unless the two tests agree Lebesgue almost everywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section
namespace CLRT.Scalar

/-- The two independent Gaussian observations of `eq:experiment` for k = 1. -/
def law (a b : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal a 1).prod (gaussianReal b 1)

/-- The rejection rule of `thm:main` for k = 1, where z is the square root
of the critical value. -/
def cutoff (z : ℝ) (x : ℝ × ℝ) : ℝ := if z < |x.1| then 1 else 0

/-- Unconditional rejection probability under `eq:experiment` for k = 1. -/
def power (f : ℝ × ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x, f x ∂law a b

/-- Measurability of the scalar rule in `thm:main`. -/
theorem measurable_cutoff (z : ℝ) : Measurable (cutoff z) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_fst.abs.measurable)
    measurable_const measurable_const

/-- The scalar rule in `thm:main` takes values in the test space. -/
theorem cutoff_mem (z : ℝ) (x : ℝ × ℝ) : cutoff z x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cutoff
  split <;> simp

/-- The equal-mixture likelihood ratio in the proof of `thm:main`. -/
def ratio (a s : ℝ) : ℝ := Real.exp (-(a ^ 2) / 2) * Real.cosh (a * s)

private theorem translate_pdf (a s : ℝ) :
    gaussianPDFReal a 1 s =
      gaussianPDFReal 0 1 s * (Real.exp (-(a ^ 2) / 2) * Real.exp (a * s)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

private theorem mix_pdf (a s : ℝ) :
    (gaussianPDFReal a 1 s + gaussianPDFReal (-a) 1 s) / 2 =
      gaussianPDFReal 0 1 s * ratio a s := by
  rw [translate_pdf a, translate_pdf (-a), neg_sq, neg_mul, ratio, Real.cosh_eq]
  ring

/-- The density formula in the proof of `thm:main` for opposite shifts. -/
theorem mixture_ratio (a s : ℝ) :
    (gaussianPDFReal 0 1 (s - a) + gaussianPDFReal 0 1 (s + a)) /
      (2 * gaussianPDFReal 0 1 s) = ratio a s := by
  have hp := gaussianPDFReal_pos 0 1 s one_ne_zero
  rw [gaussianPDFReal_sub, gaussianPDFReal_add, zero_add, zero_sub,
    div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 2) hp).ne']
  linarith only [mix_pdf a s]

/-- As used by `thm:main`, likelihood ordering is equivalent to ordering
the absolute values of S. -/
theorem ratio_lt_iff {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    ratio a s < ratio a t ↔ |s| < |t| := by
  rw [ratio, ratio, mul_lt_mul_iff_right₀ (Real.exp_pos _), Real.cosh_lt_cosh,
    abs_mul, abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha]

private def density (a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  gaussianPDFReal a 1 x.1 * gaussianPDFReal b 1 x.2

private theorem density_pos (a b : ℝ) (x : ℝ × ℝ) : 0 < density a b x :=
  mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero)

private theorem integrable_density (a b : ℝ) : Integrable (density a b) volume := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gaussianPDFReal a 1).mul_prod (integrable_gaussianPDFReal b 1)

private def weighted (f : ℝ × ℝ → ℝ) (a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  density a b x * f x

private theorem integrable_weighted {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    Integrable (weighted f a b) volume := by
  have hd := integrable_density a b
  apply hd.mono (hd.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  apply ae_of_all
  intro x
  have hp := density_pos a b x
  change ‖density a b x * f x‖ ≤ ‖density a b x‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hp,
    abs_of_nonneg (hr x).1]
  exact mul_le_of_le_one_right hp.le (hr x).2

private theorem power_eq_integral {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    power f a b = ∫ x, weighted f a b x := by
  have hi : Integrable f ((gaussianReal a 1).prod (gaussianReal b 1)) := by
    apply (integrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1, norm_one]
    exact (hr x).2
  have hw := integrable_weighted hm hr a b
  rw [Measure.volume_eq_prod] at hw
  rw [power, law, integral_prod _ hi, Measure.volume_eq_prod, integral_prod _ hw,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  dsimp only
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, weighted, density, mul_assoc, integral_const_mul]

private theorem ae_not_threshold {z : ℝ} (hz : 0 ≤ z) :
    ∀ᵐ x : ℝ × ℝ ∂volume, |x.1| ≠ z := by
  have hne (y : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ y := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact measure_singleton y
  rw [Measure.volume_eq_prod]
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun s : ℝ => |s| ≠ z) ?_
  filter_upwards [hne z, hne (-z)] with s h₁ h₂
  exact fun h => ((abs_eq hz).mp h).elim h₁ h₂

private theorem threshold_sign {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    {ψ : ℝ × ℝ → ℝ} (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (x : ℝ × ℝ) :
    0 ≤ (cutoff z x - ψ x) * (ratio a x.1 - ratio a z) := by
  unfold cutoff
  split
  next h =>
    exact mul_nonneg (sub_nonneg.mpr (hr x).2)
      (sub_nonneg.mpr ((ratio_lt_iff ha z x.1).mpr (by rwa [abs_of_nonneg hz])).le)
  next h =>
    have hle : ratio a x.1 ≤ ratio a z := by
      rw [← not_lt, ratio_lt_iff ha, abs_of_nonneg hz]
      exact h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr x).1) (sub_nonpos.mpr hle)

private def contrast (f : ℝ × ℝ → ℝ) (z a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  (weighted f a b x + weighted f (-a) b x) / 2 - ratio a z * weighted f 0 b x

private theorem contrast_eq (f : ℝ × ℝ → ℝ) (z a b : ℝ) (x : ℝ × ℝ) :
    contrast f z a b x = density 0 b x * f x * (ratio a x.1 - ratio a z) := by
  unfold contrast weighted density
  have h := congrArg (fun r : ℝ => r * gaussianPDFReal b 1 x.2 * f x) (mix_pdf a x.1)
  linarith only [h]

private theorem integrable_contrast {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (z a b : ℝ) :
    Integrable (contrast f z a b) volume :=
  (((integrable_weighted hm hr a b).add
    (integrable_weighted hm hr (-a) b)).div_const 2).sub
      ((integrable_weighted hm hr 0 b).const_mul (ratio a z))

private theorem integral_contrast {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (z a b : ℝ) :
    (∫ x, contrast f z a b x) =
      (power f a b + power f (-a) b) / 2 - ratio a z * power f 0 b := by
  have hw := integrable_weighted hm hr
  have hi : Integrable (fun x => (weighted f a b x + weighted f (-a) b x) / 2) volume :=
    ((hw a b).add (hw (-a) b)).div_const 2
  unfold contrast
  rw [integral_sub hi ((hw 0 b).const_mul _),
    integral_div, integral_add (hw a b) (hw (-a) b), integral_const_mul,
    power_eq_integral hm hr a b, power_eq_integral hm hr (-a) b, power_eq_integral hm hr 0 b]

private theorem contrast_diff (ψ : ℝ × ℝ → ℝ) (z a b : ℝ) (x : ℝ × ℝ) :
    contrast (cutoff z) z a b x - contrast ψ z a b x =
      density 0 b x * ((cutoff z x - ψ x) * (ratio a x.1 - ratio a z)) := by
  rw [contrast_eq, contrast_eq]
  ring

private theorem strict_contrast {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (b : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hm : Measurable ψ) (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hd : ¬ ψ =ᵐ[volume] cutoff z) :
    (∫ x, contrast ψ z a b x) < ∫ x, contrast (cutoff z) z a b x := by
  have hi := integrable_contrast (measurable_cutoff z) (cutoff_mem z) z a b
  have hj := integrable_contrast hm hr z a b
  have hpos : 0 ≤ fun x => contrast (cutoff z) z a b x - contrast ψ z a b x := by
    intro x
    change 0 ≤ contrast (cutoff z) z a b x - contrast ψ z a b x
    rw [contrast_diff]
    exact mul_nonneg (density_pos 0 b x).le (threshold_sign ha hz hr x)
  rw [← sub_pos, ← integral_sub hi hj]
  refine lt_of_le_of_ne (integral_nonneg hpos) ?_
  intro he
  have hae := (integral_eq_zero_iff_of_nonneg hpos (hi.sub hj)).mp he.symm
  apply hd
  filter_upwards [hae, ae_not_threshold hz] with x hx hne
  have hl : ratio a x.1 ≠ ratio a z := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((ratio_lt_iff ha _ _).mpr (by rwa [abs_of_nonneg hz])).ne
    · exact ((ratio_lt_iff ha _ _).mpr (by rwa [abs_of_nonneg hz])).ne'
  change contrast (cutoff z) z a b x - contrast ψ z a b x = 0 at hx
  rw [contrast_diff] at hx
  have heq := (mul_eq_zero.mp hx).resolve_left (density_pos 0 b x).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hl))).symm

/-- Strict Neyman–Pearson comparison from `thm:main`. The single size
inequality is at the null sharing the fixed T mean b. The two sides
average power at opposite S means with this same T mean. -/
theorem strict_mixture_loss {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (b : ℝ)
    {ψ : ℝ × ℝ → ℝ} (hm : Measurable ψ) (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hn : power ψ 0 b ≤ power (cutoff z) 0 b) (hd : ¬ ψ =ᵐ[volume] cutoff z) :
    (power ψ a b + power ψ (-a) b) / 2 <
      (power (cutoff z) a b + power (cutoff z) (-a) b) / 2 := by
  have h := strict_contrast ha hz b hm hr hd
  rw [integral_contrast hm hr, integral_contrast (measurable_cutoff z) (cutoff_mem z)] at h
  have hratio : 0 < ratio a z := mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  linarith only [h, mul_le_mul_of_nonneg_left hn hratio.le]

/-- In `thm:main` write d for the excluded slope r₃ / r₁. Both means
±1 are attainable at b = |d| + 1. Agreement follows without extending
inequalities to the excluded line by continuity. -/
theorem ae_eq_cutoff (d z : ℝ) (hz : 0 ≤ z) (ψ : ℝ × ℝ → ℝ) (hm : Measurable ψ)
    (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hn : ∀ b, power ψ 0 b ≤ power (cutoff z) 0 b)
    (ha : ∀ a b, a ≠ 0 → b ≠ d * a → power (cutoff z) a b ≤ power ψ a b) :
    ψ =ᵐ[volume] cutoff z := by
  by_contra hd
  have hp : |d| + 1 ≠ d * 1 := by linarith only [le_abs_self d]
  have hm' : |d| + 1 ≠ d * (-1) := by linarith only [neg_le_abs d]
  have hl := strict_mixture_loss zero_lt_one hz _ hm hr (hn (|d| + 1)) hd
  exact (not_lt.mpr (div_le_div_of_nonneg_right
    (add_le_add (ha 1 _ one_ne_zero hp) (ha (-1) _ (neg_ne_zero.mpr one_ne_zero) hm'))
    (by norm_num : (0 : ℝ) ≤ 2))) hl

/-- Scalar admissibility in `thm:main` at every nonnegative cutoff z, in
particular z = √c₍*₎. Every measurable randomized test with weakly
smaller null rejection and weakly greater power at all identified
alternatives must have exactly the same rejection probability at all
means, including the unidentified case and the excluded line. -/
theorem admissible (d z : ℝ) (hz : 0 ≤ z) (ψ : ℝ × ℝ → ℝ) (hm : Measurable ψ)
    (hr : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hn : ∀ b, power ψ 0 b ≤ power (cutoff z) 0 b)
    (ha : ∀ a b, a ≠ 0 → b ≠ d * a → power (cutoff z) a b ≤ power ψ a b) :
    ∀ a b, power ψ a b = power (cutoff z) a b := by
  intro a b
  rw [power_eq_integral hm hr, power_eq_integral (measurable_cutoff z) (cutoff_mem z)]
  apply integral_congr_ae
  filter_upwards [ae_eq_cutoff d z hz ψ hm hr hn ha] with x hx
  exact congrArg (fun r => density a b x * r) hx

open Filter Set
open scoped Topology

private def mass (z : ℝ) : ℝ := ∫ s in -z..z, gaussianPDFReal 0 1 s

/-- The conditional rejection probability of the scalar test from
`eq:boundary`, integrated over an arbitrary Gaussian T mean b. -/
theorem null_power {z : ℝ} (hz : 0 ≤ z) (b : ℝ) :
    power (cutoff z) 0 b = 1 - ∫ s in -z..z, gaussianPDFReal 0 1 s := by
  have hr : cutoff z =
      fun x : ℝ × ℝ => (Icc (-z) z)ᶜ.indicator (1 : ℝ → ℝ) x.1 * (1 : ℝ) := by
    funext x
    simp only [cutoff, Set.indicator, Set.mem_compl_iff, Set.mem_Icc, ← abs_le,
      not_le, Pi.one_apply, mul_one]
  rw [power, law, hr, integral_prod_mul _ (fun _ : ℝ => (1 : ℝ)),
    integral_indicator_one measurableSet_Icc.compl, measureReal_compl measurableSet_Icc]
  have hl : -z ≤ z := neg_le_self hz
  simp only [probReal_univ, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hl
      (fun s _ => gaussianPDFReal_nonneg 0 1 s))]

private theorem int_pdf (a b : ℝ) :
    IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
  (integrable_gaussianPDFReal 0 1).intervalIntegrable

private theorem mass_continuous : Continuous mass := by
  have hc := intervalIntegral.continuous_primitive int_pdf 0
  have he : mass = fun z =>
      (∫ s in (0 : ℝ)..z, gaussianPDFReal 0 1 s) -
      (∫ s in (0 : ℝ)..-z, gaussianPDFReal 0 1 s) := by
    funext z
    unfold mass
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (int_pdf 0 (-z)) (int_pdf (-z) z))
  rw [he]
  exact hc.sub (hc.comp continuous_neg)

private theorem mass_strict : StrictMono mass := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hp (a b : ℝ) (h : a < b) : 0 < ∫ s in a..b, gaussianPDFReal 0 1 s :=
    intervalIntegral.integral_pos h hc.continuousOn (fun s _ => gaussianPDFReal_nonneg _ _ _)
      ⟨a, left_mem_Icc.mpr h.le, gaussianPDFReal_pos _ _ _ one_ne_zero⟩
  intro z w h
  unfold mass
  have hl := intervalIntegral.integral_add_adjacent_intervals (int_pdf (-w) (-z)) (int_pdf (-z) z)
  have hr := intervalIntegral.integral_add_adjacent_intervals (int_pdf (-w) z) (int_pdf z w)
  linarith only [hl, hr, hp z w h, hp (-w) (-z) (neg_lt_neg h)]

/-- Existence and uniqueness of the scalar cutoff in `thm:main` for
every significance level in (0,1). The same cutoff works for every b. -/
theorem calibration {α : ℝ} (hα : 0 < α) (h₁ : α < 1) :
    ∃! z : ℝ, 0 < z ∧ ∀ b, power (cutoff z) 0 b = α := by
  have ht : Tendsto mass atTop (𝓝 1) := by
    have h := intervalIntegral_tendsto_integral (integrable_gaussianPDFReal 0 1)
      (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
    rw [integral_gaussianPDFReal_eq_one _ one_ne_zero] at h
    exact h
  obtain ⟨w, hw₁, hw₂⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (lt_mem_nhds (sub_lt_self 1 hα)))).exists
  have h₀ : mass 0 = 0 := by simp [mass]
  have htarget : 1 - α ∈ Icc (mass 0) (mass w) :=
    ⟨by rw [h₀]; exact (sub_pos.mpr h₁).le, hw₂.le⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hw₁.le mass_continuous.continuousOn htarget
  have hp : 0 < z := mass_strict.lt_iff_lt.mp (by rw [he, h₀]; exact sub_pos.mpr h₁)
  refine ⟨z, ⟨hp, ?_⟩, ?_⟩
  · intro b
    rw [null_power hz.1]
    change 1 - mass z = α
    rw [he, sub_sub_cancel]
  · rintro y ⟨hy, hpw⟩
    apply mass_strict.injective
    have h := hpw 0
    rw [null_power hy.le] at h
    change 1 - mass y = α at h
    rw [he, ← h, sub_sub_cancel]

/-- At k = 1 the first inequality of `eq:boundary` reduces to a constant
threshold, even when T is zero. -/
theorem scalar_boundary (s t z : ℝ) (hz : 0 < z) :
    s ^ 2 + (s * t) ^ 2 / z ^ 2 ≤ t ^ 2 + z ^ 2 ↔ |s| ≤ z := by
  have hp := sq_pos_of_pos hz
  have ht : 0 < t ^ 2 + z ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hp
  rw [← mul_le_mul_iff_left₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  rw [show s ^ 2 * z ^ 2 + (s * t) ^ 2 = (t ^ 2 + z ^ 2) * s ^ 2 by ring]
  rw [mul_le_mul_iff_right₀ ht, ← sq_abs s, sq_le_sq₀ (abs_nonneg _) hz.le]

end CLRT.Scalar
end
