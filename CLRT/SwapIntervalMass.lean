module

public import CLRT.SwapIntervalDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform localization of the adjacent intervals

For Appendix `sec:logproof`, the positive half of the standard normal
alone gives a lower bound on the probability between two squared
thresholds. On a fixed compact interval this controls the displacement
in the squared projection when probabilities move by d.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace CLRT.Swap
open Switch (F)

private theorem mass_eq {x y : ℝ} (hxy : x ≤ y) :
    (chiSqLaw 1).real (Ioc x y) = F y - F x := by
  rw [F,F,← measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic,Iic_sdiff_Iic]

private theorem positive_half {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (gaussianReal 0 1).real (Ioc (Real.sqrt x) (Real.sqrt y)) ≤
      (chiSqLaw 1).real (Ioc x y) := by
  have h : Ioc (Real.sqrt x) (Real.sqrt y) ⊆ (fun t : ℝ => t^2) ⁻¹' Ioc x y := by
    intro t ht
    have ht' := (Real.sqrt_nonneg _).trans ht.1.le
    exact ⟨(Real.sqrt_lt hx ht').mp ht.1,(Real.le_sqrt ht' (hx.trans hxy)).mp ht.2⟩
  rw [chiSqLaw_one,Measure.real_def _ (Ioc x y),
    Measure.map_apply (by fun_prop) measurableSet_Ioc]
  exact measureReal_mono h

private theorem normal_lower {M : ℝ} (hM : 0 < M) :
    ∃ m : ℝ, 0 < m ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ M →
      m * (y-x) ≤ (gaussianReal 0 1).real (Ioc x y) := by
  have hf : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM.le) hf.continuousOn
  refine ⟨_,gaussianPDFReal_pos 0 1 t one_ne_zero,?_⟩
  intro x y hx hxy hy
  have hb := setIntegral_mono_on (μ := volume)
    (integrableOn_const (s := Ioc x y) (C := gaussianPDFReal 0 1 t) (by finiteness))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
    (fun z hz => ht (show z ∈ Icc 0 M from ⟨hx.trans hz.1.le,hz.2.trans hy⟩))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hxy)] at hb
  rw [Measure.real_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ z),mul_comm]
  exact hb

/-- Appendix `sec:logproof`. Every interval within [0,M] has probability
at least its length divided by a common positive constant. -/
theorem inverse_bound {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ M → y-x ≤ K*(F y - F x) := by
  obtain ⟨m,hm,h⟩ := normal_lower (Real.sqrt_pos.mpr hM)
  refine ⟨2*Real.sqrt M/m,by positivity,?_⟩
  intro x y hx hxy hy
  have hu := Real.sqrt_le_sqrt hy
  have hl := Real.sqrt_le_sqrt hxy
  have hb := (h _ _ (Real.sqrt_nonneg _) hl hu).trans (positive_half hx hxy)
  rw [mass_eq hxy] at hb
  calc
    y-x = (Real.sqrt y + Real.sqrt x)*(Real.sqrt y - Real.sqrt x) := by
      rw [← sq_sub_sq,Real.sq_sqrt (hx.trans hxy),Real.sq_sqrt hx]
    _ ≤ (2*Real.sqrt M)*(Real.sqrt y - Real.sqrt x) :=
      mul_le_mul_of_nonneg_right (by linarith only [hl,hu]) (sub_nonneg.mpr hl)
    _ = (2*Real.sqrt M/m) * (m*(Real.sqrt y - Real.sqrt x)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem order_cut {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : F y ≤ F x ↔ y ≤ x := by
  refine ⟨fun h => le_of_not_gt ?_,fun h => measureReal_mono (Iic_subset_Iic.mpr h)⟩
  intro hxy
  exact ((chiCalibration 0).strict hx (hx.trans hxy.le) hxy).not_ge h

private theorem interval_preimage {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F ⁻¹' Ioc (F x) (F y) = Ioc x y := by
  ext t
  simp only [mem_preimage,mem_Ioc,← not_le,order_cut hx,order_cut hy]

private theorem strips_of_endpoints {c C K Y d x z : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2*C → y-x ≤ K*(F y - F x))
    (hY : Y ∈ Icc c C) (hd : 0 ≤ d)
    (hx : x ∈ Icc (c/2) Y) (hz : z ∈ Icc Y (2*C))
    (h₁ : F x = F Y - d) (h₂ : F z = F Y + d) : Strips c C K Y d := by
  have hx' := (show 0 ≤ c/2 by positivity).trans hx.1
  have hY' := hx'.trans hx.2
  have hz' := hY'.trans hz.1
  have hL : leftStrip Y d = Ioc x Y := by
    rw [leftStrip,← h₁,interval_preimage hx' hY']
  have hR : rightStrip Y d = Ioc Y z := by
    rw [rightStrip,← h₂,interval_preimage hY' hz']
  refine ⟨hK,hd,hY,?_,?_,?_⟩
  · rw [hL,mass_eq hx.2,h₁,sub_sub_cancel]
  · rw [hR,mass_eq hz.1,h₂,add_sub_cancel_left]
  · intro y hy
    have hm : y ∈ Ioc x z := by
      rw [hL,hR,Ioc_union_Ioc_eq_Ioc hx.2 hz.1] at hy
      exact hy
    have hu := h x Y hx' hx.2 (hz.1.trans hz.2)
    have hv := h Y z hY' hz.1 hz.2
    rw [h₁,sub_sub_cancel] at hu
    rw [h₂,add_sub_cancel_left] at hv
    exact ⟨⟨hx.1.trans hm.1.le,hm.2.trans hz.2⟩,
      abs_sub_le_iff.mpr ⟨by linarith only [hm.2,hv],by linarith only [hm.1,hu]⟩⟩

/-- Appendix `sec:logproof`. Both exchanged strips have exactly the
specified null probability, uniformly over a compact interval of
positive cutoffs and all sufficiently small widths. -/
theorem strips_uniform {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ Y ∈ Icc c C, ∀ d ∈ Icc (0:ℝ) η, Strips c C K Y d := by
  have hp := hc.trans_le hC
  have hc' : c/2 < c := by linarith only [hc]
  have hC' : C < 2*C := by linarith only [hp]
  obtain ⟨K,hK,h⟩ := inverse_bound (show 0 < 2*C by positivity)
  have h₁ : F (c/2) < F c := (chiCalibration 0).strict (show 0 ≤ c/2 by positivity) hc.le hc'
  have h₂ : F C < F (2*C) := (chiCalibration 0).strict hp.le (show 0 ≤ 2*C by positivity) hC'
  refine ⟨min (F c - F (c/2)) (F (2*C) - F C),K,
    lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂),hK,?_⟩
  intro Y hY d hd
  have ha := hc'.le.trans hY.1
  have hb := hY.2.trans hC'.le
  have hf : Continuous F := (chiCalibration 0).continuous
  have hL : F (c/2) ≤ F Y - d := by
    have hh : F c ≤ F Y := measureReal_mono (Iic_subset_Iic.mpr hY.1)
    linarith only [hh,hd.2.trans (min_le_left _ _)]
  have hR : F Y + d ≤ F (2*C) := by
    have hh : F Y ≤ F C := measureReal_mono (Iic_subset_Iic.mpr hY.2)
    linarith only [hh,hd.2.trans (min_le_right _ _)]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ha hf.continuousOn
    (show F Y - d ∈ Icc (F (c/2)) (F Y) from ⟨hL,sub_le_self _ hd.1⟩)
  obtain ⟨z,hz,he'⟩ := intermediate_value_Icc hb hf.continuousOn
    (show F Y + d ∈ Icc (F Y) (F (2*C)) from ⟨le_add_of_nonneg_right hd.1,hR⟩)
  exact strips_of_endpoints hc hK h hY hd.1 hx hz he he'

end CLRT.Swap
