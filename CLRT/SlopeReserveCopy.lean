module
public import CLRT.SlopeReservePath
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


variable {g f : ℝ → ℝ}

private theorem Calibrated.moment_int (h : Calibrated n m s A)
    (hg : ContinuousOn g strip) :
    IntegrableOn (fun d => weight s A d * g d) strip (chiSqLaw (n+1)) :=
  (h.cont.mul hg).integrableOn_compact compact_strip

private theorem Calibrated.moment_sub (h : Calibrated n m s A)
    (hg : ContinuousOn g strip) (hf : ContinuousOn f strip) :
    moment n s A (fun d => g d-f d) = moment n s A g - moment n s A f := by
  unfold moment
  simp_rw [mul_sub]
  exact integral_sub (h.moment_int hg) (h.moment_int hf)

private theorem Calibrated.moment_add (h : Calibrated n m s A)
    (hg : ContinuousOn g strip) (hf : ContinuousOn f strip) :
    moment n s A (fun d => g d+f d) = moment n s A g + moment n s A f := by
  unfold moment
  simp_rw [mul_add]
  exact integral_add (h.moment_int hg) (h.moment_int hf)

private theorem moment_const (n : ℕ) (s A r : ℝ) :
    moment n s A (fun _ => r) = normalizer n s A * r := integral_mul_const r _

private theorem moment_mul (n : ℕ) (s A r : ℝ) (g : ℝ → ℝ) :
    moment n s A (fun d => g d * r) = moment n s A g * r := by
  unfold moment
  simp_rw [←mul_assoc]
  exact integral_mul_const _ _

private theorem centered_cont (n : ℕ) (s A : ℝ) :
    ContinuousOn (fun d => d-mean n s A) strip := by fun_prop

theorem Calibrated.pair (h : Calibrated n m s A) (hg : ContinuousOn g strip) (x : ℝ) :
    moment n s A (fun y => (x-y)*(g x-g y)) =
      (x-mean n s A)*g x*normalizer n s A -
        (x-mean n s A)*moment n s A g +
          moment n s A (fun d => (d-mean n s A)*g d) := by
  let w := mean n s A
  have hh : (fun y => (x-y)*(g x-g y)) =
      fun y => ((x-w)*g x - g y*(x-w)) - (y-w)*g x + (y-w)*g y := by
    ext y;ring
  rw [hh,h.moment_add (by fun_prop) (by fun_prop),
    h.moment_sub (by fun_prop) (by fun_prop),
    h.moment_sub continuousOn_const (by fun_prop),moment_const,moment_mul,moment_mul]
  unfold w
  rw [h.center]
  ring

/-- Independent-copy identity used in `sec:invariant`. Both copies
are integrated with the same unnormalized weight on [1, 2]. -/
theorem Calibrated.copy_identity (h : Calibrated n m s A) (hg : ContinuousOn g strip) :
    moment n s A (fun x => moment n s A (fun y => (x-y)*(g x-g y))) =
    2*(normalizer n s A)^2*covariance n s A g := by
  simp_rw [h.pair hg]
  have hc := centered_cont n s A
  rw [h.moment_add (by fun_prop) continuousOn_const,
    h.moment_sub (by fun_prop) (by fun_prop),moment_mul,moment_mul,moment_const,h.center]
  unfold covariance
  have hn := h.normalizer_pos
  field_simp
  ring

private theorem Calibrated.moment_mono (h : Calibrated n m s A)
    (hg : ContinuousOn g strip) (hf : ContinuousOn f strip)
    (hle : ∀ x ∈ strip, g x ≤ f x) :
    moment n s A g ≤ moment n s A f := by
  exact setIntegral_mono_on (h.moment_int hg) (h.moment_int hf) meas_strip
    fun x hx => mul_le_mul_of_nonneg_left (hle x hx) (h.weight_pos hx).le

private theorem Calibrated.pair_cont (h : Calibrated n m s A) (hg : ContinuousOn g strip) :
    ContinuousOn (fun x => moment n s A (fun y => (x-y)*(g x-g y))) strip := by
  simp_rw [h.pair hg]
  fun_prop

theorem Calibrated.variance_copy (h : Calibrated n m s A) :
    moment n s A (fun x => moment n s A (fun y => (x-y)^2)) =
    2*(normalizer n s A)^2*variance n s A := by
  have hc : ContinuousOn (fun y => y) strip := continuousOn_id
  have hi := h.copy_identity hc
  simp only [←sq] at hi
  rw [hi,covariance,← h.moment_shift hc (mean n s A),variance]
  simp only [sq]

/-- The independent-copy identity converts the smallest slope of the
conditional likelihood along the boundary into a covariance lower bound. -/
theorem Calibrated.copy_bound (h : Calibrated n m s A) (hg : ContinuousOn g strip)
    {r : ℝ} (he : MonotoneOn (fun d => g d-r*d) strip) :
    r * variance n s A ≤ covariance n s A g := by
  have hc : ContinuousOn (fun y => y) strip := continuousOn_id
  have hp : 0 < 2*(normalizer n s A)^2 := by have := h.normalizer_pos; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [←h.copy_identity hg,mul_left_comm,mul_comm r,←h.variance_copy,←moment_mul]
  have hv := h.pair_cont hc
  simp only [←sq] at hv
  apply h.moment_mono (by fun_prop) (h.pair_cont hg)
  intro x hx
  rw [←moment_mul]
  apply h.moment_mono (by fun_prop) (by fun_prop)
  intro y hy
  rcases le_total x y with hl|hl
  · have hh : g x-r*x ≤ g y-r*y := he hx hy hl
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
  have hh : g y-r*y ≤ g x-r*x := he hy hx hl
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]

end CLRT.SlopeReserve

