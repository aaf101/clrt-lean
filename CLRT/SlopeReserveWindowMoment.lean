module
public import CLRT.SlopeReserveWindowPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


variable {δ E : ℝ} {p : ℝ × ℝ}

variable {w R : ℝ}


theorem change_product (h : Fit n α ℓ H t z E δ)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun p => change n α ℓ H L t p * g p) (ydLaw n) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (band_compact (start ℓ t))).exists_bound_of_continuousOn
    (s:=Icc (z/2) (2*z) ×ˢ band (start ℓ t)) hg.continuousOn
  apply Integrable.of_bound ((change_int n α ℓ H L t).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) |M|
  filter_upwards with p
  by_cases hp : change n α ℓ H L t p = 0
  · simp [hp]
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
  have hv := h.support hp
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_change _ _ _ _ _ _ p)).trans
    ((hM p ⟨hv.2,hv.1⟩).trans (le_abs_self _))

theorem change_first (h : Fit n α ℓ H t z E δ) (ht : L ≤ t) (w : ℝ) :
    (∫ p, change n α ℓ H L t p * (p.2-w) ∂ydLaw n) =
    ∫ d in band (start ℓ t), (cdf (old n α t-oldSlope n α t*d) -
      cdf (new n α ℓ H t-newSlope H t*d)) * (d-w) ∂chiSqLaw (n+1) := by
  rw [ydLaw,integral_prod_symm _ (change_product h (fun p => p.2-w) (by fun_prop)),
    ← integral_indicator (band_meas _)]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  by_cases hd : d ∈ band (start ℓ t)
  · have hi : Integrable (1:ℝ → ℝ) (chiSqLaw 1) := integrable_const _
    dsimp only
    rw [indicator_of_mem hd,integral_mul_const]
    apply congrArg (· * (d-w))
    rw [cdf,cdf,←integral_indicator_one measurableSet_Iic,←integral_indicator_one measurableSet_Iic,
      ←integral_sub (hi.indicator measurableSet_Iic) (hi.indicator measurableSet_Iic)]
    exact integral_congr_ae (ae_of_all _ fun y => by simp [indicator,block,change,ht,hd])
  simp [indicator,block,change,ht,hd]

theorem cdf_secant {x y c C k : ℝ} (hc : 0 < c)
    (hk : ∀ y ∈ Icc c C, k ≤ density 0 y) (hx : x ∈ Icc c C) (hy : y ∈ Icc c C) :
    k*(x-y)^2 ≤ (cdf x-cdf y)*(x-y) := by
  have hm : MonotoneOn (fun v => cdf v-k*v) (Icc c C) := by
    have hd (v) (hv : v ∈ Icc c C) : HasDerivAt (fun v => cdf v-k*v) (density 0 v-k) v := by
      simpa using! (CalDerivative.cdf_deriv 0 (hc.trans_le hv.1)).sub
        ((hasDerivAt_id' v).const_mul k)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    intro v hv
    rw [(hd v (interior_subset hv)).deriv]
    exact sub_nonneg.mpr (hk v (interior_subset hv))
  rcases le_total x y with hl|hl
  · have hh : cdf x-k*x ≤ cdf y-k*y := hm hx hy hl
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
  have hh : cdf y-k*y ≤ cdf x-k*x := hm hy hx hl
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]

theorem Fit.close (h : Fit n α ℓ H t z E δ) (hy : |y-z| ≤ E/t^2) :
    y ∈ Icc (z/2) (2*z) := by
  have hx := abs_le.mp (hy.trans h.small)
  constructor <;> linarith

theorem centered_lower (n : ℕ) (hz : 0 < z) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ α ℓ H t E L w : ℝ, Fit n α ℓ H t z E δ → L ≤ t →
      new n α ℓ H t - old n α t = (newSlope H t - oldSlope n α t)*w →
      k * (chiSqLaw (n+1)).real (band (start ℓ t)) / t^2 ≤
      ∫ p, change n α ℓ H L t p * (p.2-w) ∂ydLaw n := by
  obtain ⟨k,U,hk,_,hh⟩ := density_band (half_pos hz) (by linarith : z/2 ≤ 2*z)
  obtain ⟨v,hv,he⟩ := band_apart n
  refine ⟨k*δ*v,by positivity,?_⟩
  intro α ℓ H t E L w h ht hw
  let q := newSlope H t-oldSlope n α t
  have hp := one_pos.trans_le h.time
  have hq : 0 < q := (div_pos hδ (sq_pos_of_pos hp)).trans_le h.inc
  rw [change_first h ht]
  have hi := (he _ h.cal.base w)
  have h₁ : IntegrableOn (fun d => k*(δ/t^2)*(d-w)^2)
      (band (start ℓ t)) (chiSqLaw (n+1)) :=
    ContinuousOn.integrableOn_compact (band_compact _) (by fun_prop)
  have h₂ : IntegrableOn (fun d => (cdf (old n α t-oldSlope n α t*d) -
      cdf (new n α ℓ H t-newSlope H t*d)) * (d-w)) (band (start ℓ t)) (chiSqLaw (n+1)) := by
    have := cdf_cont
    exact ContinuousOn.integrableOn_compact (band_compact _) (by fun_prop)
  apply le_trans _ (setIntegral_mono_on h₁ h₂ (band_meas _) ?_)
  · rw [integral_const_mul]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hi (show 0 ≤ k*(δ/t^2) by positivity))
  intro d hd
  have hx := cdf_secant (half_pos hz) (fun _ hu => (hh _ hu).1)
    (h.close (h.old_bound d hd)) (h.close (h.new_bound d hd))
  have hy : old n α t-oldSlope n α t*d-(new n α ℓ H t-newSlope H t*d) = (d-w)*q := by
    unfold q
    nlinarith only [hw]
  rw [hy] at hx
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show δ/t^2 ≤ q from h.inc) hk.le) (sq_nonneg _)).trans
  exact le_of_mul_le_mul_right (by nlinarith only [hx]) hq

/-- Integrated finite-increment version of the covariance estimate in
`sec:invariant`. The common crossing of the two lines replaces the
weighted mean in the infinitesimal formula. -/
theorem gain_lower (n : ℕ) (hz : 0 < z) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ α ℓ H t E L a b R : ℝ, Fit n α ℓ H t z E δ → L ≤ t →
      0 < a → 0 ≤ R → PathBound n a b t ℓ H z E R →
      k * (chiSqLaw (n+1)).real (band (start ℓ t)) * R /
        (t^2*sphereF (0:Fin (n+2)) ((b*t)^2)) ≤ conditional n α ℓ H L a b t := by
  obtain ⟨k,hk,hc⟩ := centered_lower n hz hδ
  refine ⟨k,hk,?_⟩
  intro α ℓ H t E L a b R h ht ha hR hb
  obtain ⟨w,hw,he⟩ := h.cross hδ
  have hi := change_product (L:=L) h (fun p => p.2-w) (by fun_prop)
  have hj := change_product (L:=L) h _ (SlopeReserve.K_cont n a (b*t))
  let V := Reserve.K n a (b*t) (old n α t-oldSlope n α t*w) w
  have hm : (∫ p, R * (change n α ℓ H L t p * (p.2-w)) ∂ydLaw n) ≤
      ∫ p, change n α ℓ H L t p * Reserve.K n a (b*t) p.1 p.2 -
        change n α ℓ H L t p * V ∂ydLaw n := by
    apply integral_mono (hi.const_mul R) (hj.sub ((change_int _ _ _ _ _ _).mul_const V))
    intro p
    simp only [Function.uncurry,Pi.sub_apply,←mul_sub]
    exact h.change_bound hz hδ hw he ha hb p
  have hh : (∫ p, change n α ℓ H L t p ∂ydLaw n) = 0 := by
    have hw : Integrable (1 : ℝ × ℝ → ℝ) (ydLaw n) := integrable_const _
    simp only [change,ite_eq_left ht]
    rw [integral_sub (hw.indicator (block_meas _ _ _)) (hw.indicator (block_meas _ _ _)),
      block_mass,block_mass,h.cal.equal]
    exact sub_self _
  simp only [Function.uncurry] at hj
  rw [integral_const_mul,integral_sub hj ((change_int _ _ _ _ _ _).mul_const V),
    integral_mul_const,hh,zero_mul,sub_zero] at hm
  rw [conditional,← div_div]
  apply div_le_div_of_nonneg_right _ (sphereF_pos _ (sq_nonneg _)).le
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (hc _ _ _ _ _ _ _ h ht he) hR).trans hm)

end CLRT.SlopeWindow

