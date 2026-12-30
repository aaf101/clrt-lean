module

public import CLRT.ABCLagStrip
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common endpoint rescaling and domination for `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.ABC.Lag

variable {X : Type*} [TopologicalSpace X] {K : Set X} {D P : ℝ}
  {B R : X × ℝ → ℂ} {ω : X → ℂ}

def core (D P : ℝ) (ω : ℂ) (B R : ℝ → ℂ) :=
  (P:ℂ)^ω * ∫ ξ in (0:ℝ)..D, (ξ:ℂ)^(ω-1) * B ξ * Complex.exp (-(R ξ * ↑(P*ξ)))

def truncated (D P : ℝ) (ω : ℂ) (B R : ℝ → ℂ) :=
  (Iic (P*D)).indicator (fun t : ℝ =>
    (t:ℂ)^(ω-1) * B (t/P) * Complex.exp (-(R (t/P) * t)))

def leading (ω B R : ℂ) :=
  ∫ t in Ioi (0:ℝ), (t:ℂ)^(ω-1) * B * Complex.exp (-(R*t))

/-- Rescale by the inverse large parameter. -/
theorem core_eq (hd : 0 < D) (hP : 0 < P) (ω : ℂ) (B R : ℝ → ℂ) :
    core D P ω B R = ∫ t in Ioi (0:ℝ), truncated D P ω B R t := by
  let g (t : ℝ) := (t:ℂ)^(ω-1) * B (t/P) * Complex.exp (-(R (t/P) * t))
  have ht := intervalIntegral.integral_comp_mul_left (a := 0) (b := D) g hP.ne'
  rw [mul_zero] at ht
  rw [truncated,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi,← intervalIntegral.integral_of_le (mul_pos hP hd).le]
  change _ = ∫ t in (0:ℝ)..P*D, g t
  have he : (∫ t in (0:ℝ)..P*D, g t) = (P:ℂ) * ∫ ξ in (0:ℝ)..D, g (P*ξ) := by
    rw [ht,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hP.ne',
      Complex.ofReal_one,one_mul]
  rw [core,he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  dsimp only [g]
  rw [mul_div_cancel_left₀ _ hP.ne',Complex.ofReal_mul,Complex.ofReal_mul_cpow hP.le,
    Complex.cpow_sub ω 1 (Complex.ofReal_ne_zero.mpr hP.ne'),Complex.cpow_one]
  simp only [← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hP.ne')]

/-- Uniform hypotheses on the compact set of scales and angles. -/
structure Data (K : Set X) (D : ℝ) (ω : X → ℂ) (B R : X × ℝ → ℂ) : Prop where
  compact : IsCompact K
  length : 0 < D
  exponent : ContinuousOn ω K
  exponent_pos : ∀ p ∈ K, 0 < (ω p).re
  coeff : ContinuousOn B (K ×ˢ Icc 0 D)
  rate : ContinuousOn R (K ×ˢ Icc 0 D)
  rate_pos : ∀ p ∈ K ×ˢ Icc 0 D, 0 < (R p).re

omit [TopologicalSpace X] in
theorem scaled_mem {x : X} (hx : x ∈ K) (hP : 0 < P) {t : ℝ} (ht : 0 < t) (hm : t ≤ P*D) :
    (x,t/P) ∈ K ×ˢ Icc (0:ℝ) D :=
  ⟨hx,div_nonneg ht.le hP.le,(div_le_iff₀' hP).mpr hm⟩

theorem Data.measurable (h : Data K D ω B R) (hP : 0 < P) {x : X} (hx : x ∈ K) :
    AEStronglyMeasurable (truncated D P (ω x) (fun t => B (x,t)) (fun t => R (x,t)))
      (volume.restrict (Ioi 0)) := by
  rw [truncated,aestronglyMeasurable_indicator_iff measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
  have hi : MapsTo (fun t => (x,t/P)) (Ioc (0:ℝ) (P*D)) (K ×ˢ Icc 0 D) :=
    fun _ ht => scaled_mem hx hP ht.1 ht.2
  have hc : ContinuousOn (fun t : ℝ => (x,t/P)) (Ioc (0:ℝ) (P*D)) := by fun_prop
  exact ((Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
    (fun t (ht : t ∈ Ioc (0:ℝ) (P*D)) => Complex.ofReal_mem_slitPlane.mpr ht.1)).mul (h.coeff.comp hc hi)).mul
    (Complex.continuous_exp.comp_continuousOn (((h.rate.comp hc hi).mul
      Complex.continuous_ofReal.continuousOn).neg))

private theorem radial_int {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t^(a-1) * Real.exp (-c*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < a-1 by linarith) zero_lt_one hc

theorem Data.envelope (h : Data K D ω B R) (hn : K.Nonempty) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ P : ℝ, 0 < P → ∀ x ∈ K, ∀ t : ℝ, 0 < t →
        ‖truncated D P (ω x) (fun r => B (x,r)) (fun r => R (x,r)) t‖ ≤ b t := by
  have hc := h.compact.prod (isCompact_Icc (a := 0) (b := D))
  have hn' := hn.prod (nonempty_Icc.mpr h.length.le)
  obtain ⟨a,ha,hmin⟩ := h.compact.exists_isMinOn hn
    (Complex.continuous_re.comp_continuousOn h.exponent)
  obtain ⟨u,hu,hmax⟩ := h.compact.exists_isMaxOn hn
    (Complex.continuous_re.comp_continuousOn h.exponent)
  obtain ⟨r,hr,hc₀⟩ := hc.exists_isMinOn hn' (Complex.continuous_re.comp_continuousOn h.rate)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn h.coeff
  have hb := h.rate_pos r hr
  have hm := (norm_nonneg _).trans (hM r hr)
  refine ⟨fun t => (t^((ω a).re-1)*Real.exp (-(R r).re*t) +
      t^((ω u).re-1)*Real.exp (-(R r).re*t))*M,
    ((radial_int (h.exponent_pos a ha) hb).add (radial_int (h.exponent_pos u hu) hb)).mul_const _,?_⟩
  intro P hP x hx t ht
  dsimp only
  by_cases hh : t ≤ P*D
  · have hi := scaled_mem hx hP ht hh
    rw [truncated,indicator_of_mem (show t ∈ Iic (P*D) from hh),norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re,Complex.norm_exp,
      Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      ← neg_mul,mul_right_comm,← add_mul]
    refine mul_le_mul (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      (hM _ hi) (norm_nonneg _) (by positivity)
    · rcases le_total t 1 with ht'|ht'
      · exact (Real.rpow_le_rpow_of_exponent_ge ht ht' (sub_le_sub_right (hmin hx) 1)).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le ht' (sub_le_sub_right (hmax hx) 1)).trans
          (le_add_of_nonneg_left (by positivity))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hc₀ hi)) ht.le)
  · rw [truncated,indicator_of_notMem (show t ∉ Iic (P*D) from hh),norm_zero]
    positivity

/-- `eq:ABC`. The leading integral persists when the lag parameter
and angle both vary along a convergent sequence. -/
theorem Data.limit (h : Data K D ω B R) {x : ℕ → X} {y : X} {P : ℕ → ℝ}
    (hx : ∀ j, x j ∈ K) (hy : y ∈ K) (ht : Tendsto x atTop (𝓝 y)) (hP : Tendsto P atTop atTop) :
    Tendsto (fun j => core D (P j) (ω (x j)) (fun t => B (x j,t)) (fun t => R (x j,t))) atTop
      (𝓝 (leading (ω y) (B (y,0)) (R (y,0)))) := by
  obtain ⟨b,hb,hu⟩ := h.envelope ⟨y,hy⟩
  have hP₀ := hP.eventually (eventually_gt_atTop 0)
  refine Tendsto.congr' (f₁ := fun j => ∫ t in Ioi (0:ℝ),
    truncated D (P j) (ω (x j)) (fun r => B (x j,r)) (fun r => R (x j,r)) t)
      (hP₀.mono fun _ hj => (core_eq h.length hj _ _ _).symm) ?_
  unfold leading
  refine tendsto_integral_filter_of_dominated_convergence b
    (hP₀.mono fun j hj => h.measurable hj (hx j)) ?_ hb ?_
  · filter_upwards [hP₀] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact hu _ hj _ (hx j) t ht'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have ht₀ : 0 < t := ht'
  have he : ∀ᶠ j in atTop, t ≤ P j * D :=
    (hP.eventually (eventually_ge_atTop (t/D))).mono fun _ hj =>
      (div_le_iff₀ h.length).mp hj
  have h₁ : Tendsto (fun j => (x j,t/P j)) atTop (𝓝[K ×ˢ Icc 0 D] (y,0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds (tendsto_const_nhds.div_atTop hP),?_⟩
    filter_upwards [hP₀,he] with j hj he'
    exact scaled_mem (hx j) hj ht₀ he'
  have hz : (y,(0:ℝ)) ∈ K ×ˢ Icc (0:ℝ) D := ⟨hy,left_mem_Icc.mpr h.length.le⟩
  have hB := (h.coeff (y,0) hz).tendsto.comp h₁
  have hR := (h.rate (y,0) hz).tendsto.comp h₁
  have hω : Tendsto (fun j => (t:ℂ)^(ω (x j)-1)) atTop (𝓝 ((t:ℂ)^(ω y-1))) := by
    have hh := (h.exponent y hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hx⟩)
    exact tendsto_const_nhds.cpow (hh.sub_const 1) (Complex.ofReal_mem_slitPlane.mpr ht₀)
  refine ((hω.mul hB).mul (Complex.continuous_exp.continuousAt.tendsto.comp
    (hR.mul_const (t:ℂ)).neg)).congr' ?_
  filter_upwards [he] with j hj
  rw [truncated,indicator_of_mem (show t ∈ Iic (P j * D) from hj)]
  rfl

/-- For real parameters the leading integral evaluates by the gamma identity. -/
theorem leading_real {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (b : ℂ) :
    leading a b r = ((↑((1/r)^a * Real.Gamma a : ℝ)):ℂ) * b := by
  rw [leading,← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,← integral_complex_ofReal,
    ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h₀ : 0 < t := ht
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_cpow h₀.le,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem leading_pos {a b r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) (hb : 0 < b.re)
    (hai : a.im = 0) (hri : r.im = 0) : 0 < (leading a b r).re := by
  have he (z : ℂ) (hz : z.im = 0) : (↑z.re:ℂ) = z :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
  have hh := leading_real ha hr b
  rw [he a hai,he r hri] at hh
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos ha)) hb

end CLRT.ABC.Lag
