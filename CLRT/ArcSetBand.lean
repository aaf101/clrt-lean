module

public import CLRT.ArcTrueLine

/-! Exact change of variable on the central band in `sec:arcproof`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

def angles := Icc (-(π/2)) (π/2)
def localBand := Icc (-(1/2:ℝ)) (1/2)
def core := angles ∩ Real.sin ⁻¹' localBand
def density := localBand.indicator (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹)

theorem core_measurable : MeasurableSet core :=
  measurableSet_Icc.inter (Real.measurable_sin measurableSet_Icc)

theorem core_image : Real.sin '' core = localBand := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy.2
  · intro hx
    have hl : -(1/2:ℝ) ≤ x := hx.1
    have hu : x ≤ 1/2 := hx.2
    have he := Real.sin_arcsin (show -1 ≤ x by linarith) (show x ≤ 1 by linarith)
    exact ⟨Real.arcsin x,⟨Real.arcsin_mem_Icc _,show Real.sin (Real.arcsin x) ∈ localBand by rwa [he]⟩,he⟩

private theorem den_lb {x : ℝ} (hx : x ∈ localBand) :
    (1:ℝ)/2 ≤ Real.sqrt (1-x^2) := by
  have hl : -(1/2:ℝ) ≤ x := hx.1
  have hu : x ≤ 1/2 := hx.2
  have hs : x^2 ≤ 1/4 := by nlinarith
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem density_zero : density 0 = 1 := by
  rw [density,indicator_of_mem (by norm_num [localBand] : (0:ℝ) ∈ localBand)]
  norm_num

theorem density_local : LocalDensity density 2 := by
  have hm : Measurable density := Measurable.indicator (by fun_prop) measurableSet_Icc
  have hb : ∀ x, density x ∈ Icc (0:ℝ) 2 := by
    intro x
    by_cases hx : x ∈ localBand
    · rw [density,indicator_of_mem hx]
      have h := den_lb hx
      exact ⟨by positivity,(inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)⟩
    · rw [density,indicator_of_notMem hx]
      norm_num
  refine ⟨hm,?_,hb,?_⟩
  · have hi : IntegrableOn (fun _ : ℝ => (2:ℝ)) localBand := by
      exact continuous_const.integrableOn_Icc
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h := hb x
    rw [density, indicator_of_mem hx] at h
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  · have hc : ContinuousAt (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2)]
      with x hx
    exact indicator_of_mem hx _

theorem centered_eq (R : ℝ) (F : ℝ → ℝ → ℝ) :
    centered R F = ∫ t in angles, F (R*Real.sin t) (R*Real.cos t) := by
  rw [centered,intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(π/2) ≤ π/2),
    angles,integral_Icc_eq_integral_Ioc]

/-- `sec:arcproof`. On the central chart, s = sin θ has density
1/√(1−s²) in the unnormalized arc measure. -/
theorem core_integral (R : ℝ) (F : ℝ → ℝ → ℝ) :
    (∫ t in core, F (R*Real.sin t) (R*Real.cos t)) =
      ∫ x, F (R*x) (R*Real.sqrt (1-x^2)) * density x := by
  let g := fun x : ℝ => F (R*x) (R*Real.sqrt (1-x^2)) * (Real.sqrt (1-x^2))⁻¹
  have hd : ∀ t ∈ core, HasDerivWithinAt Real.sin (Real.cos t) core t :=
    fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt
  have hn : InjOn Real.sin core := Real.strictMonoOn_sin.injOn.mono inter_subset_left
  have he : (fun x => F (R*x) (R*Real.sqrt (1-x^2)) * density x) = localBand.indicator g := by
    funext x
    by_cases hx : x ∈ localBand <;> simp [hx,g,density,indicator]
  rw [he,integral_indicator (show MeasurableSet localBand from measurableSet_Icc),← core_image,
    integral_image_eq_integral_abs_deriv_smul core_measurable hd hn]
  refine setIntegral_congr_fun core_measurable fun t ht => ?_
  have hc := Real.cos_eq_sqrt_one_sub_sin_sq ht.1.1 ht.1.2
  have hp : 0 < Real.cos t := hc.symm ▸ (lt_of_lt_of_le (by norm_num) (den_lb ht.2))
  dsimp only [g]
  rw [← hc,abs_of_pos hp,smul_eq_mul]
  field_simp

theorem centered_split (R : ℝ) {F : ℝ → ℝ → ℝ}
    (hc : Continuous (fun t => F (R*Real.sin t) (R*Real.cos t))) :
    centered R F = (∫ x, F (R*x) (R*Real.sqrt (1-x^2))*density x) +
      ∫ t in coreᶜ ∩ angles, F (R*Real.sin t) (R*Real.cos t) := by
  have hi : IntegrableOn (fun t => F (R*Real.sin t) (R*Real.cos t)) angles :=
    hc.integrableOn_Icc
  rw [centered_eq, ← integral_add_compl core_measurable hi,
    Measure.restrict_restrict core_measurable,Measure.restrict_restrict core_measurable.compl,
    inter_eq_self_of_subset_left (show core ⊆ angles from inter_subset_left),core_integral]

theorem outer_sin {t : ℝ} (ht : t ∈ coreᶜ ∩ angles) :
    1/4 ≤ Real.sin t ^ 2 := by
  have h : ¬ Real.sin t ∈ localBand := fun hh => ht.1 ⟨ht.2,hh⟩
  simp only [localBand,mem_Icc,not_and_or,not_le] at h
  rcases h with h|h <;> nlinarith

theorem outer_bound {F : ℝ → ℝ → ℝ} (R : ℝ) {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ)
    (hb : ∀ a b, ‖F a b‖ ≤ K*Real.exp (-γ*a^2)) :
    ‖∫ t in coreᶜ ∩ angles, F (R*Real.sin t) (R*Real.cos t)‖ ≤
      (K * volume.real (coreᶜ ∩ angles)) * Real.exp (-(γ/4)*R^2) := by
  have hfin : volume (coreᶜ ∩ angles) < ∞ :=
    (measure_mono inter_subset_right).trans_lt (measure_Icc_lt_top)
  rw [mul_right_comm]
  refine norm_setIntegral_le_of_norm_le_const hfin (fun t ht => (hb _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hK
  rw [Real.exp_le_exp,mul_pow]
  have h := mul_le_mul_of_nonneg_left (outer_sin ht) (by positivity : 0 ≤ γ * R^2)
  linarith

end CLRT.Arc

