module
public import CLRT.SlopeReserveDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration on the entire residual interval in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeReserve
open FirstOrder
open CalDerivative (density)
open Reserve (K)

variable {n : ℕ} {s u A B m y d a b α t L H c C z : ℝ}


def moment (n : ℕ) (s A : ℝ) (g : ℝ → ℝ) :=
  ∫ d in strip, weight s A d * g d ∂chiSqLaw (n+1)

def variance (n : ℕ) (s A : ℝ) :=
  moment n s A (fun d => (d-mean n s A)^2) / normalizer n s A

def covariance (n : ℕ) (s A : ℝ) (g : ℝ → ℝ) :=
  moment n s A (fun d => (d-mean n s A)*g d) / normalizer n s A

theorem Calibrated.weight_pos (h : Calibrated n m s A) {d : ℝ} (hd : d ∈ strip) :
    0 < weight s A d := CalDerivative.density_pos _ (h.pos d hd)

theorem Calibrated.mean_mem (h : Calibrated n m s A) : mean n s A ∈ strip := by
  have hi : IntegrableOn (fun d => weight s A d * d) strip (chiSqLaw (n+1)) :=
    (h.cont.mul continuousOn_id).integrableOn_compact compact_strip
  rw [strip,mem_Icc,mean,le_div_iff₀ h.normalizer_pos,div_le_iff₀ h.normalizer_pos,
    one_mul,normalizer,mul_comm (2:ℝ),← integral_mul_const]
  exact ⟨setIntegral_mono_on h.integrable hi meas_strip
    (fun d hd => le_mul_of_one_le_right (h.weight_pos hd).le hd.1),
    setIntegral_mono_on hi (h.integrable.mul_const 2) meas_strip
      (fun d hd => mul_le_mul_of_nonneg_left hd.2 (h.weight_pos hd).le)⟩

theorem Calibrated.center (h : Calibrated n m s A) :
    moment n s A (fun d => d - mean n s A) = 0 := by
  have hi : IntegrableOn (fun d => weight s A d * d) strip (chiSqLaw (n+1)) :=
    (h.cont.mul continuousOn_id).integrableOn_compact compact_strip
  unfold moment
  simp_rw [mul_sub]
  rw [integral_sub hi (h.integrable.mul_const _),integral_mul_const,mean,
    show (∫ d in strip, weight s A d ∂chiSqLaw (n+1)) = normalizer n s A from rfl,
    mul_div_cancel₀ _ h.normalizer_pos.ne',sub_self]

theorem Calibrated.moment_shift (h : Calibrated n m s A) {g : ℝ → ℝ}
    (hg : ContinuousOn g strip) (a : ℝ) :
    moment n s A (fun d => (d-mean n s A)*(g d - a)) =
    moment n s A (fun d => (d-mean n s A)*g d) := by
  have hi : IntegrableOn (fun d => weight s A d * (d-mean n s A)) strip (chiSqLaw (n+1)) :=
    (h.cont.mul (continuousOn_id.sub continuousOn_const)).integrableOn_compact compact_strip
  have hi' : IntegrableOn (fun d => weight s A d * ((d-mean n s A)*g d)) strip (chiSqLaw (n+1)) :=
    (h.cont.mul ((continuousOn_id.sub continuousOn_const).mul hg)).integrableOn_compact compact_strip
  simp only [moment,mul_sub _ (g _) _,mul_sub (weight _ _ _)]
  simp_rw [←mul_assoc _ _ a]
  rw [integral_sub hi' (hi.mul_const _),integral_mul_const]
  have hc := h.center
  unfold moment at hc
  rw [hc,zero_mul,sub_zero]

theorem Calibrated.covariance_ge (h : Calibrated n m s A) {g : ℝ → ℝ}
    (hg : ContinuousOn g strip) {r : ℝ} (he : MonotoneOn (fun d => g d-r*d) strip) :
    r * variance n s A ≤ covariance n s A g := by
  let w := mean n s A
  rw [variance,covariance,←mul_div_assoc,← h.moment_shift hg (g w)]
  apply div_le_div_of_nonneg_right _ h.normalizer_pos.le
  unfold moment
  rw [←integral_const_mul]
  have hw : ContinuousOn (fun d => d-mean n s A) strip := continuousOn_id.sub continuousOn_const
  apply setIntegral_mono_on
    ((continuousOn_const.mul (h.cont.mul (hw.pow 2))).integrableOn_compact compact_strip)
    ((h.cont.mul (hw.mul (hg.sub continuousOn_const))).integrableOn_compact compact_strip)
    meas_strip
  intro d hd
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (h.weight_pos hd).le
  change r * (d-w)^2 ≤ (d-w)*(g d-g w)
  have hm : w ∈ strip := h.mean_mem
  rcases le_total w d with hl|hl
  · have hh : g w-r*w ≤ g d-r*d := he hm hd hl
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  have hh : g d-r*d ≤ g w-r*w := he hd hm hl
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

private theorem apart (n : ℕ) (w : ℝ) :
    ∃ V : Set ℝ, MeasurableSet V ∧ V ⊆ strip ∧
      min (Reserve.mlo n) (Reserve.mhi n) ≤ (chiSqLaw (n+1)).real V ∧
      ∀ d ∈ V, (1:ℝ)/16 ≤ (d-w)^2 := by
  by_cases h : w ≤ 3/2
  · refine ⟨Reserve.hi,measurableSet_Icc,
      Icc_subset_Icc (by norm_num) le_rfl,min_le_right _ _,?_⟩
    intro d hd
    nlinarith only [show (1:ℝ)/4 ≤ d-w by linarith [hd.1]]
  refine ⟨Reserve.lo,measurableSet_Icc,Icc_subset_Icc le_rfl (by norm_num),
    min_le_left _ _,?_⟩
  intro d hd
  nlinarith only [show (1:ℝ)/4 ≤ w-d by linarith [hd.2]]

/-- Appendix `sec:invariant`. Uniform lower bounds for both the normalizing
integral and the normalized variance along all paths in a compact positive band. -/
theorem variance_uniform (n : ℕ) (hc : 0 < c) (hC : c ≤ C) :
    ∃ k : ℝ, 0 < k ∧ ∀ m s A : ℝ, Calibrated n m s A →
      (∀ d ∈ strip, A-s*d ∈ Icc c C) → k ≤ normalizer n s A ∧ k ≤ variance n s A := by
  have hf : ContinuousOn (density 0) (Icc c C) := fun _ h =>
    (density_cont (hc.trans_le h.1)).continuousWithinAt
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hC) hf
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hC) hf
  have h₁ := CalDerivative.density_pos 0 (hc.trans_le hl.1)
  have h₂ := CalDerivative.density_pos 0 (hc.trans_le hr.1)
  let D := min (Reserve.mlo n) (Reserve.mhi n)
  have hd : 0 < D := lt_min (Reserve.mlo_mem n).1 (Reserve.mhi_mem n).1
  refine ⟨min ((chiSqLaw (n+1)).real strip * density 0 l)
    (D*(density 0 l*(1/16))/density 0 r),
    lt_min (mul_pos (strip_pos n) h₁) (by positivity),?_⟩
  intro m s A h hh
  have hlo (d) (hd : d ∈ strip) : density 0 l ≤ weight s A d := hmin (hh d hd)
  have hhi (d) (hd : d ∈ strip) : weight s A d ≤ density 0 r := hmax (hh d hd)
  constructor
  · have hw := setIntegral_mono_on (integrable_const (density 0 l)) h.integrable
      meas_strip hlo
    rw [setIntegral_const,smul_eq_mul] at hw
    exact (min_le_left _ _).trans hw
  have hN : normalizer n s A ≤ density 0 r := by
    have hw := setIntegral_mono_on h.integrable (integrable_const (density 0 r))
      meas_strip hhi
    rw [setIntegral_const,smul_eq_mul] at hw
    exact hw.trans (mul_le_of_le_one_left h₂.le measureReal_le_one)
  obtain ⟨V,hV,hsub,hm,hv⟩ := apart n (mean n s A)
  have hi : IntegrableOn (fun d => weight s A d * (d-mean n s A)^2) strip (chiSqLaw (n+1)) :=
    (h.cont.mul ((continuousOn_id.sub continuousOn_const).pow 2)).integrableOn_compact compact_strip
  have hu := setIntegral_mono_on (integrable_const (density 0 l * ((1:ℝ)/16))) (hi.mono_set hsub)
    hV (fun d hd => mul_le_mul (hlo d (hsub hd)) (hv d hd) (by norm_num)
      (h.weight_pos (hsub hd)).le)
  rw [setIntegral_const,smul_eq_mul] at hu
  have hv' : D*(density 0 l*(1/16)) ≤ moment n s A (fun d => (d-mean n s A)^2) :=
    ((mul_le_mul_of_nonneg_right hm (by positivity)).trans hu).trans
      (setIntegral_mono_set hi ((ae_restrict_mem meas_strip).mono fun d hd =>
        mul_nonneg (h.weight_pos hd).le (sq_nonneg _)) (ae_of_all _ (fun _ => @hsub _)))
  exact (min_le_right _ _).trans
    (div_le_div₀ (le_trans (by positivity) hv') hv' h.normalizer_pos hN)

end CLRT.SlopeReserve

