module

public import CLRT.CriticalLossEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

variable {f : LossBase k → ℂ → ℝ → ℂ} {K : ℝ}

private theorem loss_analytic_near {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : CriticalBranch U s) (hη : 0 < η)
    (g : ℂ → X → ℂ) {B : X → ℝ} (hi : Integrable B μ)
    (hm : ∀ z ∈ U, Measurable (g z))
    (ha : ∀ p, AnalyticOnNhd ℂ (fun z => g z p) U)
    (hb : ∀ᵐ p ∂μ, ∀ z, LossNear U s η z → ‖g z p‖ ≤ B p) :
    AnalyticAt ℂ (fun z => ∫ p, g z p ∂μ) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1, Integrable (g z) μ := by
  classical
  obtain ⟨V,hv,ho,hu⟩ := mem_nhds_iff.mp (lossNear_nhds h hη)
  have hV {z} (hz : z ∈ V) : z ∈ U := (hv hz).1
  let G (z : ℂ) := if z ∈ V then g z else fun _ => (0:ℂ)
  have he {z : ℂ} (hz : z ∈ V) : G z = g z := ite_eq_left hz
  have hm' (z : ℂ) : AEStronglyMeasurable (G z) μ := by
    by_cases hz : z ∈ V
    · rw [he hz]
      exact (hm z (hV hz)).aestronglyMeasurable
    · rw [show G z = _ from ite_eq_right hz]
      exact aestronglyMeasurable_const
  have ha' : AnalyticOnNhd ℂ (fun z => ∫ p, G z p ∂μ) V := by
    refine analytic_integral_on ho hm' (fun p => ?_) (fun z hz => ?_)
    · exact (show DifferentiableOn ℂ (fun z => g z p) V from fun z hz =>
        (ha p z (hV hz)).differentiableAt.differentiableWithinAt).congr
          (fun _ hy => congrFun (he hy) _)
    · refine ⟨B,hi,V,ho.mem_nhds hz,hb.mono (fun p hp y hy => ?_)⟩
      rw [he hy]
      exact hp y (hv hy)
  refine ⟨(ha' 1 hu).congr ?_,?_⟩
  · filter_upwards [ho.mem_nhds hu] with z hz
    rw [he hz]
  · filter_upwards [lossNear_nhds h hη] with z hz
    exact hi.mono' (hm z hz.1).aestronglyMeasurable (hb.mono fun _ hp => hp z hz)

theorem loss_left (h : CriticalBranch U s) (hη : 0 < η)
    (hm : ∀ z ∈ U, Measurable (fun p : LossBase k × ℝ => f p.1 z p.2))
    (hb : ∀ z, LossNear U s η z → LossBounds f s v η R K z) :
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      Measurable (fun p : LossBase k × ℝ => f p.1 t p.2) ∧
      Integrable (fun p => f p t 0) (lossBaseLaw k) ∧
      Integrable (lossDiff s f t) ((lossBaseLaw k).prod (volume.restrict (Ioc (0:ℝ) v))) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  filter_upwards [ht.eventually (lossNear_nhds h hη),self_mem_nhdsWithin] with t hz ht'
  have hi := lossEnvelope_integrable k K (show t < 1 from ht')
  have hh := hm t hz.1
  refine ⟨hh,hi.mono' (hh.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((lossBaseLaw_mem k).mono (fun _ hp => (hb t hz).base _ hp.1 hp.2)),?_⟩
  have hx := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
    (by norm_num : -1 < -(7:ℝ)/8)).1
  refine (hi.mul_prod hx).mono' (lossDiff_measurable hh).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lossBaseLaw_mem k),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hx
  exact (hb t hz).left _ hp.1 hp.2 _ hx

theorem loss_region_measurable (k : ℕ) (R : ℝ) :
    MeasurableSet {p : LossBase k | R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2} := by
  unfold colSq
  rw [Set.ofPred_and]
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

theorem discarded_loss_zero (h : CriticalBranch U s) (hη : 0 < η) (hv : 0 < v)
    (hm : ∀ z ∈ U, Measurable (fun p : LossBase k × ℝ => f p.1 z p.2))
    (ha : ∀ p, ∀ x ∈ Icc (0:ℝ) v, AnalyticOnNhd ℂ (fun z => f p z x) U)
    (hb : ∀ z, LossNear U s η z → LossBounds f s v η R K z) :
    let B := {p : LossBase k | R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2}
    AnalyticAt ℂ (fun z => ∫ p in Bᶜ, (v:ℂ)^(s z+1)*f p z 0 ∂lossBaseLaw k) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1, IntegrableOn (fun p => (v:ℂ)^(s z+1)*f p z 0) Bᶜ (lossBaseLaw k) := by
  intro B
  have hi := lossEnvelope_integrable k (v⁻¹*K) (show 1-η/8 < 1 by linarith)
  refine loss_analytic_near h hη _ (hi.integrableOn (s := Bᶜ)) ?_ ?_ ?_
  · intro z hz
    exact measurable_const.mul ((hm z hz).comp (measurable_id.prodMk measurable_const))
  · intro p z hz
    exact (analyticAt_const.cpow ((h.analytic z hz).add analyticAt_const)
      (Complex.ofReal_mem_slitPlane.mpr hv)).mul (ha p 0 ⟨le_rfl,hv.le⟩ z hz)
  · filter_upwards [ae_restrict_of_ae (lossBaseLaw_mem k),
      ae_restrict_mem (loss_region_measurable k R).compl] with p hp ht
    exact fun z hz => (hb z hz).outer p hp.1 hp.2 ht

def lossDrop (k : ℕ) (v η R : ℝ) : Set (LossBase k × ℝ) :=
  {p | p.2 ∈ Ioc 0 (lossCut v η R p.1)}

theorem lossDrop_measurable (k : ℕ) (v η R : ℝ) : MeasurableSet (lossDrop k v η R) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((lossCut_measurable k v η R).comp measurable_fst))

private theorem loss_fubini {g : LossBase k × ℝ → ℂ}
    (hi : Integrable ((lossDrop k v η R).indicator g) ((lossBaseLaw k).prod volume)) :
    (∫ p, (lossDrop k v η R).indicator g p ∂(lossBaseLaw k).prod volume) =
      (∫ p, ∫ x in Ioc (0:ℝ) (lossCut v η R p), g (p,x) ∂volume ∂lossBaseLaw k) ∧
    Integrable (fun p => ∫ x in Ioc (0:ℝ) (lossCut v η R p), g (p,x)) (lossBaseLaw k) := by
  have he (p : LossBase k) :
      (∫ x, (lossDrop k v η R).indicator g (p,x)) =
        ∫ x in Ioc (0:ℝ) (lossCut v η R p), g (p,x) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases h : x ∈ Ioc (0:ℝ) (lossCut v η R p)
    · rw [indicator_of_mem (show (p,x) ∈ lossDrop k v η R from h),indicator_of_mem h]
    · rw [indicator_of_notMem (show (p,x) ∉ lossDrop k v η R from h),indicator_of_notMem h]
  rw [integral_prod _ hi]
  constructor
  · simp only [he]
  · simpa only [he] using hi.integral_prod_left

/-- Absolute product integrability and analyticity of the centered discarded
angular integral at one in `sec:rapid`. -/
theorem discarded_loss (h : CriticalBranch U s) (hη : 0 < η) (hv : 0 < v)
    (hcut : Real.exp (-η*R) ≤ v) (hK : 0 < K)
    (hm : ∀ z ∈ U, Measurable (fun p : LossBase k × ℝ => f p.1 z p.2))
    (ha : ∀ p, ∀ x ∈ Icc (0:ℝ) v, AnalyticOnNhd ℂ (fun z => f p z x) U)
    (hb : ∀ z, LossNear U s η z → LossBounds f s v η R K z) :
    AnalyticAt ℂ (fun z => ∫ p, ∫ x in Ioc (0:ℝ) (lossCut v η R p),
      lossDiff s f z (p,x) ∂volume ∂lossBaseLaw k) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1,
        Integrable (fun p => ∫ x in Ioc (0:ℝ) (lossCut v η R p), lossDiff s f z (p,x))
          (lossBaseLaw k) ∧
        Integrable ((lossDrop k v η R).indicator (lossDiff s f z))
          ((lossBaseLaw k).prod volume) := by
  let g (z : ℂ) := (lossDrop k v η R).indicator (lossDiff s f z)
  have hi := lossEnvelope_integrable k K (show 1-η/8 < 1 by linarith)
  have hx := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
    (by norm_num : -1 < -(7:ℝ)/8)).1.integrable_indicator measurableSet_Ioc
  have hm' (z : ℂ) (hz : z ∈ U) : Measurable (g z) :=
    (lossDiff_measurable (hm z hz)).indicator (lossDrop_measurable k v η R)
  have ha' (p : LossBase k × ℝ) : AnalyticOnNhd ℂ (fun z => g z p) U := by
    by_cases hp : p ∈ lossDrop k v η R
    · have hu : p.2 ∈ Icc (0:ℝ) v :=
        ⟨hp.1.le,hp.2.trans (lossCut_mem hv hη hcut p.1).2⟩
      simp only [g,indicator_of_mem hp,lossDiff]
      exact fun z hz => (analyticAt_const.cpow (h.analytic z hz)
        (Complex.ofReal_mem_slitPlane.mpr hp.1)).mul
          ((ha p.1 p.2 hu z hz).sub (ha p.1 0 ⟨le_rfl,hv.le⟩ z hz))
    simp only [g,indicator_of_notMem hp]
    exact fun _ _ => analyticAt_const
  have h' := loss_analytic_near h hη g (hi.mul_prod hx) hm' ha'
  have hh : ∀ᵐ p ∂(lossBaseLaw k).prod (volume : Measure ℝ), ∀ z, LossNear U s η z →
      ‖g z p‖ ≤ lossEnvelope K (1-η/8) p.1 *
        (Ioc (0:ℝ) v).indicator (fun x => x^(-(7:ℝ)/8)) p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lossBaseLaw_mem k)] with p ht
    intro z hz
    unfold g
    by_cases hp : p ∈ lossDrop k v η R
    · have hu : p.2 ∈ Ioc (0:ℝ) v :=
        ⟨hp.1,hp.2.trans (lossCut_mem hv hη hcut p.1).2⟩
      rw [indicator_of_mem hp,indicator_of_mem hu]
      exact (hb z hz).small p.1 ht.1 ht.2 p.2 hp
    rw [indicator_of_notMem hp,norm_zero]
    exact mul_nonneg (by unfold lossEnvelope colSq; positivity)
      (indicator_nonneg (s := Ioc (0:ℝ) v) (f := fun x : ℝ => x^(-(7:ℝ)/8))
        (fun _ hx => Real.rpow_nonneg hx.1.le _) _)
  obtain ⟨hd,hint⟩ := h' hh
  exact ⟨hd.congr (hint.mono (fun _ hz => (loss_fubini hz).1)),
    hint.mono (fun _ hz => ⟨(loss_fubini hz).2,hz⟩)⟩

end CLRT.ABC

