module

public import CLRT.PlugScatterBart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change from independent coordinates to volume on the positive cone in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

private theorem rescale {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal c * f (c*v)) = ∫⁻ z, f z := by
  have hm : Measurable (fun v => c*v) := measurable_const.mul measurable_id
  have he : volume.map (fun v => c*v) = ENNReal.ofReal c⁻¹ • volume := by
    ext E hE
    rw [Measure.map_apply hm hE,Real.volume_preimage_mul_left hc.ne',
      abs_of_pos (inv_pos.mpr hc),smul_apply,smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hf hm,he,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul]


private theorem triple {f : Mat → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p) = ∫⁻ x, ∫⁻ y, ∫⁻ z, f (x,y,z) := by
  rw [Measure.volume_eq_prod,lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun p : ℝ × ℝ => f (x,p)) := hf.comp
    (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable]

private theorem bart_pd_iff (q : Mat) : bart q ∈ pd ↔ q ∈ positive := by
  refine ⟨fun h => ?_,bart_mem⟩
  have hq : 0 < q.1 := h.1
  have he : det (bart q) = q.1*q.2.2 := by
    rw [det,bart]
    dsimp only
    rw [mul_pow,Real.sq_sqrt hq.le]
    ring
  exact ⟨hq,pos_of_mul_pos_right (he ▸ h.2) hq.le⟩


/-- `sec:pluglik`. For fixed first squared length, translate the last
entry and scale the signed coordinate by the first length. -/
theorem bart_volume {f : Mat → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in positive, ENNReal.ofReal √q.1 * f (bart q)) = ∫⁻ A in pd, f A := by
  let g := pd.indicator f
  have hg : Measurable g := hf.indicator pd_measurable
  have he : positive.indicator (fun q => ENNReal.ofReal √q.1 * f (bart q)) =
      fun q => ENNReal.ofReal √q.1 * g (bart q) := by
    funext q
    by_cases hq : q ∈ positive
    · rw [indicator_of_mem hq,show g (bart q) = f (bart q) from indicator_of_mem (bart_mem hq) _]
    · rw [indicator_of_notMem hq,show g (bart q) = 0 from
        indicator_of_notMem (mt (bart_pd_iff q).mp hq) _,mul_zero]
  have hj : Measurable (fun q => ENNReal.ofReal √q.1 * g (bart q)) :=
    measurable_fst.sqrt.ennreal_ofReal.mul (hg.comp bart_measurable)
  rw [← lintegral_indicator positive_measurable,← lintegral_indicator pd_measurable,he,
    triple hj,triple hg]
  apply lintegral_congr
  intro x
  by_cases hx : 0 < x
  · have hm : Measurable (fun p : ℝ × ℝ => g (x,p)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    have hs : Measurable (fun y => ∫⁻ z, g (x,y,z)) := hm.lintegral_prod_right'
    refine Eq.trans ?_ (rescale (sqrt_pos_of_pos hx) hs)
    refine lintegral_congr fun v => ?_
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (ENNReal.ofReal √x * ·)
      (lintegral_add_left_eq_self (fun z => g (x,√x*v,z)) (v^2))
  have hz (v w : ℝ) : g (x,v,w) = 0 := indicator_of_notMem (show (x,v,w) ∉ pd from fun h => hx h.1) _
  simp only [bart,hz,mul_zero,lintegral_zero]


/-- `sec:pluglik`. The central scatter density on positive matrices
includes its explicit normalization. -/
theorem bart_wishart (hk : 2 ≤ k) : (bartLaw k).map bart = wishartLaw k := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun q => ENNReal.ofReal √q.1 * ENNReal.ofReal (wishart k (bart q))) :=
    measurable_fst.sqrt.ennreal_ofReal.mul
      (((wishart_measurable k).comp bart_measurable).ennreal_ofReal)
  have hg : Measurable (fun S => ENNReal.ofReal (wishart k S) * f S) :=
    (wishart_measurable k).ennreal_ofReal.mul hf
  have hu : Measurable (fun a => f (bart a)) := hf.comp bart_measurable
  rw [lintegral_map hf bart_measurable,bart_density hk,
    lintegral_withDensity_eq_lintegral_mul _ hm hu,wishartLaw,
    lintegral_withDensity_eq_lintegral_mul _ (wishart_measurable k).ennreal_ofReal hf]
  simp only [Pi.mul_apply,mul_assoc]
  exact bart_volume hg


theorem scatter_wishart (hk : 2 ≤ k) :
    (columnsLaw (0 : Fin k → ℝ) 0).map scatter = wishartLaw k := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  exact (scatter_law n).trans (bart_wishart hk)

theorem wishart_probability (hk : 2 ≤ k) : IsProbabilityMeasure (wishartLaw k) := by
  rw [← bart_wishart hk]
  exact (Measure.isProbabilityMeasure_map_iff bart_measurable.aemeasurable).mpr inferInstance

theorem wishart_pd (hk : 2 ≤ k) : ∀ᵐ A ∂wishartLaw k, A ∈ pd := by
  rw [← bart_wishart hk,ae_map_iff (p := fun A => A ∈ pd) bart_measurable.aemeasurable pd_measurable]
  exact (bart_positive hk).mono (fun _ h => bart_mem h)

theorem scatter_pd (hk : 2 ≤ k) :
    ∀ᵐ p ∂columnsLaw (0 : Fin k → ℝ) 0, scatter p ∈ pd := by
  have h := wishart_pd hk
  rwa [← scatter_wishart hk,ae_map_iff (p := fun A => A ∈ pd) (scatter_measurable k).aemeasurable pd_measurable] at h

theorem wishart_factor (hk : 2 ≤ k) : (wishartLaw k).map factor = bartLaw k := by
  rw [← bart_wishart hk,Measure.map_map factor_measurable bart_measurable]
  exact (Measure.map_congr ((bart_positive hk).mono fun _ h => factor_bart h)).trans
    Measure.map_id

end CLRT.Plug
