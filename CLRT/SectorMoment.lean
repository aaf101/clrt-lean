module

public import CLRT.SectorBasic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint integration in Appendix B.1

Both end segments in `eq:continuation-sectors` have the same rescaling.
The statement below treats the amplitude as a continuous function on a
compact set of parameters. It supplies the relative little-o bound needed
in the argument even if the large parameter and both directions move.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Metric Set
namespace CLRT.Sector

def gaussWeight (m : ℕ) (x : ℝ) := x^m * Real.exp (-(x^2)/2)

def halfMoment (m : ℕ) := ∫ x in Ioi (0:ℝ), gaussWeight m x

private theorem gaussWeight_integrable (m : ℕ) : IntegrableOn (gaussWeight m) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 1/2) (by linarith [(Nat.cast_nonneg (α := ℝ) m)] : -1 < (m:ℝ))
  simp only [Real.rpow_natCast] at h
  have hf : gaussWeight m = fun x => x^m*Real.exp (-(1/2)*x^2) := by
    funext x
    unfold gaussWeight
    rw [show -(x^2)/2 = -(1/2)*x^2 by ring]
  rwa [hf]

theorem halfMoment_zero : (Real.sqrt (2/Real.pi)) * halfMoment 0 = 1 := by
  have he : gaussWeight 0 = fun x => Real.exp (-(1/2)*x^2) := by
    funext x
    simp only [gaussWeight, pow_zero,one_mul]
    ring_nf
  rw [halfMoment,he,integral_gaussian_Ioi,← mul_div_assoc,← Real.sqrt_mul (by positivity)]
  rw [show (2:ℝ)/Real.pi*(Real.pi/(1/2)) = 2^2 by field_simp]
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def edgeAverage (m : ℕ) (R : ℝ) (F : ℝ × ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∫ t in (0:ℝ)..(1/2), (R:ℂ) * ((gaussWeight m (R*t):ℂ) * F (t,p))


variable {F : ℝ × ℂ × ℂ → ℂ} {P : Set (ℂ × ℂ)}

private def scaled (m : ℕ) (R : ℝ) (F : ℝ × ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  (Iic (R/2)).indicator (fun s : ℝ => (gaussWeight m s : ℂ) * F (s/R,p))

private theorem scaled_eq (m : ℕ) {R : ℝ} (hR : 0 < R) (p : ℂ × ℂ) :
    edgeAverage m R F p = ∫ s in Ioi (0:ℝ), scaled m R F p s := by
  let f (s : ℝ) := (gaussWeight m s : ℂ) * F (s/R,p)
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1/2) f hR.ne'
  simp only [f,mul_zero,mul_one_div,mul_div_cancel_left₀ _ hR.ne'] at he
  rw [scaled, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ R/2),
    edgeAverage, intervalIntegral.integral_const_mul, he, Complex.real_smul,← mul_assoc,
    ← Complex.ofReal_mul,mul_inv_cancel₀ hR.ne',Complex.ofReal_one,one_mul]

private theorem scaled_meas (m : ℕ) {R : ℝ} (hR : 0 < R) {p : ℂ × ℂ} (hp : p ∈ P)
    (hf : ContinuousOn F ((Icc (0:ℝ) (1/2)) ×ˢ P)) :
    AEStronglyMeasurable (scaled m R F p) (volume.restrict (Ioi 0)) := by
  rw [scaled,aestronglyMeasurable_indicator_iff measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
  apply ContinuousOn.mul (by unfold gaussWeight; fun_prop)
  apply hf.comp (f := fun s : ℝ => (s/R,p)) (by fun_prop)
  intro s hs
  exact ⟨⟨div_nonneg hs.1.le hR.le,(div_le_iff₀ hR).mpr (by linarith [hs.2])⟩,hp⟩


private theorem moving_average (m : ℕ) (hP : IsCompact P)
    (hf : ContinuousOn F ((Icc (0:ℝ) (1/2)) ×ˢ P))
    {R : ℕ → ℝ} {p : ℕ → ℂ × ℂ} {v : ℂ × ℂ}
    (hp : ∀ j, p j ∈ P) (hv : v ∈ P) (hl : Tendsto p atTop (𝓝 v))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun j => edgeAverage m (R j) F (p j)) atTop
      (𝓝 (↑(halfMoment m) * F (0,v))) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hP).exists_bound_of_continuousOn hf
  let W (x : ℝ) := ‖gaussWeight m x‖ * B
  let L (s : ℝ) := (gaussWeight m s : ℂ) * F (0,v)
  have hi : Integrable W (volume.restrict (Ioi 0)) :=
    (gaussWeight_integrable m).norm.mul_const _
  have he : ∫ s in Ioi (0:ℝ), L s = ↑(halfMoment m) * F (0,v) := by
    rw [halfMoment,← integral_complex_ofReal,← integral_mul_const]
  have hra := hR.eventually (eventually_gt_atTop 0)
  rw [← he]
  refine Tendsto.congr' (f₁ := fun j => ∫ s in Ioi (0:ℝ), scaled m (R j) F (p j) s)
    (hra.mono fun j hj => (scaled_eq m hj (p j)).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence W
    (hra.mono fun j hj => scaled_meas m hj (hp j) hf) ?_ hi ?_
  · filter_upwards [hra] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h₀ : 0 < s := hs
    by_cases h : s ≤ R j / 2
    · have hu : (s/R j,p j) ∈ Icc (0:ℝ) (1/2) ×ˢ P :=
        ⟨⟨div_nonneg h₀.le hj.le,(div_le_iff₀ hj).mpr (by linarith)⟩,hp j⟩
      rw [scaled,indicator_of_mem (show s ∈ Iic (R j/2) from h),norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hB _ hu) (norm_nonneg _)
    · have hB' : 0 ≤ B := (norm_nonneg _).trans (hB (0,v) ⟨⟨le_rfl,by norm_num⟩,hv⟩)
      rw [scaled,indicator_of_notMem (show s ∉ Iic (R j/2) from h),norm_zero]
      exact mul_nonneg (norm_nonneg _) hB'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h₀ : 0 < s := hs
    have hu : ∀ᶠ j in atTop, s ≤ R j / 2 :=
      (hR.eventually (eventually_ge_atTop (2*s))).mono fun _ hj => by linarith
    have ht : Tendsto (fun j => (s/R j,p j)) atTop
        (𝓝[Icc (0:ℝ) (1/2) ×ˢ P] (0,v)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds.div_atTop hR).prodMk_nhds hl,?_⟩
      filter_upwards [hra,hu] with j hj hh
      exact ⟨⟨div_nonneg h₀.le hj.le,(div_le_iff₀ hj).mpr (by linarith)⟩,hp j⟩
    have hf' := (hf _ ⟨⟨le_rfl,by norm_num⟩,hv⟩).tendsto.comp ht
    refine (hf'.const_mul (gaussWeight m s : ℂ)).congr' ?_
    filter_upwards [hu] with j hj
    rw [scaled,indicator_of_mem (show s ∈ Iic (R j/2) from hj)]
    rfl


/-- Uniform endpoint asymptotic in `eq:continuation-sectors`. -/
theorem edge_uniform (m : ℕ) (hP : IsCompact P)
    (hf : ContinuousOn F ((Icc (0:ℝ) (1/2)) ×ˢ P)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ P,
      ‖edgeAverage m R F p - ↑(halfMoment m) * F (0,p)‖ ≤ ε := by
  by_contra! hn
  have hb (j : ℕ) : ∃ R : ℝ, j ≤ R ∧ ∃ p ∈ P,
      ε < ‖edgeAverage m R F p - ↑(halfMoment m) * F (0,p)‖ := by
    obtain ⟨R,hu,hr⟩ := (hn.and_eventually (eventually_ge_atTop (j:ℝ))).exists
    exact ⟨R,hr,hu⟩
  choose R hR p hp he using hb
  have hr : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  obtain ⟨v,hv,φ,hφ,hl⟩ := hP.tendsto_subseq hp
  have ht := moving_average m hP hf (fun j => hp (φ j)) hv hl (hr.comp hφ.tendsto_atTop)
  have hu : Tendsto (fun j => ((0:ℝ),p (φ j))) atTop
      (𝓝[Icc (0:ℝ) (1/2) ×ˢ P] (0,v)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hl,?_⟩
    exact Eventually.of_forall (fun j => ⟨⟨le_rfl,by norm_num⟩,hp _⟩)
  have ht' := (hf _ ⟨⟨le_rfl,by norm_num⟩,hv⟩).tendsto.comp hu
  have hlim := (ht.sub (ht'.const_mul (halfMoment m : ℂ))).norm
  rw [sub_self,norm_zero] at hlim
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact (he (φ j)).not_ge hj.le

end CLRT.Sector
