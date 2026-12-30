module

public import CLRT.AngularMomentDefs
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! A scalar chart for the small-angle region in `sec:logproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CLRT.AngularMixture

def scale (y : ℝ) := Real.sqrt (1+y^2)

def chart (y : ℝ) := y / scale y

theorem scale_ge (y : ℝ) : 1 ≤ scale y :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg y])

theorem scale_pos (y : ℝ) : 0 < scale y := zero_lt_one.trans_le (scale_ge y)

theorem scale_sq (y : ℝ) : scale y ^ 2 = 1+y^2 :=
  Real.sq_sqrt (by positivity)

theorem chart_neg (y : ℝ) : chart (-y) = -chart y := by simp [chart,scale,neg_div]

theorem chart_mem {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    chart r ^ 2 ∈ Ioo (0:ℝ) (1/2) := by
  have h := hr.1
  rw [chart,div_pow,scale_sq]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [h,hr.2]

private theorem chart_deriv (y : ℝ) : HasDerivAt chart ((scale y ^ 3)⁻¹) y := by
  have hp := scale_pos y
  have h : HasDerivAt scale (y / scale y) y := by
    have hx := (((hasDerivAt_id' y).pow 2).const_add 1).sqrt
      (show 1 + y ^ 2 ≠ 0 by positivity)
    convert hx using 1
    · rfl
    change y / scale y = (↑(2:ℕ) * y ^ (2 - 1) * 1) / (2 * scale y)
    norm_num
    ring
  convert (hasDerivAt_id' y).div h hp.ne' using 1
  · rfl
  field_simp
  linarith only [scale_sq y]

private theorem chart_mono : StrictMono chart := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(chart_deriv y).deriv]
  exact inv_pos.mpr (pow_pos (scale_pos _) _)

private theorem chart_pos_integral (g : ℝ → ℝ≥0∞) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫⁻ y in Icc 0 r, g (chart y)) ≤
      8 * ∫⁻ t in Ioo 0 (Real.sqrt (chart r ^ 2)), g t := by
  have hz : chart 0 = 0 := by simp [chart]
  have hsub : chart '' Icc 0 r ⊆ Icc 0 (chart r) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hz ▸ chart_mono.monotone hy.1,chart_mono.monotone hy.2⟩
  have he := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Icc (fun y (_ : y ∈ Icc 0 r) => (chart_deriv y).hasDerivWithinAt)
    (chart_mono.monotone.monotoneOn _) g
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Real.sqrt_sq (show 0 ≤ chart r by rw [← hz]; exact chart_mono.monotone hr.1.le)]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set (f := g) hsub) 8)
  rw [he,← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' measurableSet_Icc
  intro y hy
  have h₁ : scale y ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by nlinarith only [hy.1,hy.2,hr.2]⟩
  have h₂ : scale y ^ 3 ≤ 8 := by
    exact (pow_le_pow_left₀ (scale_pos y).le h₁ 3).trans (by norm_num)
  have h₃ : (1 : ℝ≥0∞) ≤ 8 * ENNReal.ofReal ((scale y ^ 3)⁻¹) := by
    have hj : (1:ℝ) ≤ 8 * (scale y ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (scale_pos _) _),one_mul]
      exact h₂
    simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)] using ENNReal.ofReal_le_ofReal hj
  simpa only [one_mul,mul_assoc] using mul_le_mul_left h₃ (g (chart y))

/-- `sec:logproof`. Absolute slope enters the angular variable through
t² = y² / (1 + y²). Each half of the band has bounded inverse Jacobian. -/
theorem chart_integral (g : ℝ → ℝ≥0∞) (hg : ∀ t, g (-t) = g t)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫⁻ y in Icc (-r) r, g (chart y)) ≤
      16 * ∫⁻ t in Ioo 0 (Real.sqrt (chart r ^ 2)), g t := by
  have hs : Icc (-r) r ⊆ (fun x : ℝ => -x) '' Icc 0 r ∪ Icc 0 r := by
    intro y hy
    rcases le_total y 0 with h|h
    · exact Or.inl ⟨-y,⟨neg_nonneg.mpr h,neg_le.mp hy.1⟩,neg_neg y⟩
    · exact Or.inr ⟨h,hy.2⟩
  have hm : AntitoneOn (fun x : ℝ => -x) (Icc 0 r) :=
    fun _ _ _ _ h => neg_le_neg h
  have he := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    (f := fun x : ℝ => -x) measurableSet_Icc
    (fun y _ => (hasDerivAt_id' y).neg.hasDerivWithinAt)
    hm (fun y => g (chart y))
  refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [he]
  simp only [neg_neg,ENNReal.ofReal_one,one_mul,chart_neg,hg]
  have hp := chart_pos_integral g hr
  exact (add_le_add hp hp).trans_eq (by rw [← add_mul]; norm_num)

/-- `sec:logproof`. Rescaling the mean vector expands volume, so pulling a nonnegative
function back by this rescaling can only decrease its integral. -/
theorem scale_integral {k : ℕ} (y : ℝ) {g : (Fin k → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ W, g (scale y • W)) ≤ ∫⁻ V, g V := by
  rw [← lintegral_map hg (show Measurable (fun W : Fin k → ℝ => scale y • W) by fun_prop),
    Measure.map_addHaar_smul volume (scale_pos y).ne',lintegral_smul_measure]
  have hi := one_le_pow₀ (scale_ge y) (n := Module.finrank ℝ (Fin k → ℝ))
  apply mul_le_of_le_one_left zero_le
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hi)),ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ hi

end CLRT.AngularMixture
