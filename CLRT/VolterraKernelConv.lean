module

public import CLRT.AnalyticAverage
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Straight-segment convolution of the calibration kernel in `lem:flat`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Volterra

/-- `lem:flat`. The j-fold convolution for j ≥ 1. The zero index is unused. -/
def conv (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | 1 => F
  | j+2 => fun z => z * ∫ t in Ioc (0:ℝ) 1,
      F ((1-t:ℝ)*z) * conv F (j+1) (t*z)

theorem conv_one (F : ℂ → ℂ) : conv F 1 = F := by rw [conv]

theorem conv_succ (F : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    conv F (j+2) z = z * ∫ t in Ioc (0:ℝ) 1,
      F ((1-t:ℝ)*z) * conv F (j+1) (t*z) := by rw [conv]

theorem conv_zero (F : ℂ → ℂ) (j : ℕ) : conv F (j+2) 0 = 0 := by
  rw [conv_succ,zero_mul]

variable {F G : ℂ → ℂ} {z : ℂ} {R C : ℝ}

private theorem in_disk {t : ℝ} (hz : z ∈ ball (0:ℂ) R) (ht : t ∈ Icc (0:ℝ) 1) :
    (t:ℂ)*z ∈ ball (0:ℂ) R := by
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    (by simpa [mem_ball] using hz)

private theorem in_disk_sub {t : ℝ} (hz : z ∈ ball (0:ℂ) R) (ht : t ∈ Icc (0:ℝ) 1) :
    ((1-t:ℝ):ℂ)*z ∈ ball (0:ℂ) R :=
  in_disk hz ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

private theorem segment_norm {j : ℕ} (hC : 0 ≤ C)
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (hG : ∀ w ∈ ball (0:ℂ) R, ‖G w‖ ≤ C^(j+1) * ‖w‖^j / j.factorial)
    (hz : z ∈ ball (0:ℂ) R) :
    ‖z * ∫ t in Ioc (0:ℝ) 1, F ((1-t:ℝ)*z) * G (t*z)‖ ≤
      C^(j+2) * ‖z‖^(j+1) / (j+1).factorial := by
  let B := C^(j+2) * ‖z‖^j / (j.factorial:ℝ)
  have hi : IntegrableOn (fun t : ℝ => B * t^j) (Ioc (0:ℝ) 1) :=
    ((show Continuous (fun t : ℝ => B * t^j) by fun_prop).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_)
    (norm_nonneg z)) ?_
  rotate_left
  · rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_pow,
      one_pow,zero_pow (Nat.succ_ne_zero j),sub_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
    unfold B
    rw [pow_succ ‖z‖]
    exact le_of_eq (by rw [div_eq_mul_inv _ (_ * _),mul_inv]; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    simp only [norm_mul]
    refine (mul_le_mul (hF _ (in_disk_sub hz ht')) (hG _ (in_disk hz ht'))
      (norm_nonneg _) hC).trans_eq ?_
    rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg ht.1.le,mul_pow]
    unfold B
    ring

/-- `lem:flat`. The factorial bound along the straight segments of a disk
depends only on the bound for the original kernel. -/
theorem conv_bound (hC : 0 ≤ C) (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (j : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
    ‖conv F (j+1) z‖ ≤ C^(j+1) * ‖z‖^j / j.factorial := by
  induction j generalizing z with
  | zero => simpa [conv_one] using hF z hz
  | succ j ih =>
    rw [conv_succ]
    exact segment_norm hC hF ih hz

private theorem segment_analytic {D : ℝ} (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R)) (hg : AnalyticOnNhd ℂ G (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C)
    (hG : ∀ w ∈ ball (0:ℂ) R, ‖G w‖ ≤ D) :
    AnalyticOnNhd ℂ (fun z => ∫ t in Ioc (0:ℝ) 1,
      F ((1-t:ℝ)*z) * G (t*z)) (ball (0:ℂ) R) := by
  classical
  let B := ball (0:ℂ) R
  let I := Ioc (0:ℝ) 1
  let H := fun z : ℂ => fun t : ℝ => if z ∈ B ∧ t ∈ I then
    F ((1-t:ℝ)*z) * G (t*z) else 0
  have hm (z : ℂ) : AEStronglyMeasurable (H z) (volume.restrict I) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    by_cases hz : z ∈ B
    · have h₁ := hf.continuousOn.comp
        (show ContinuousOn (fun t : ℝ => ((1-t:ℝ):ℂ)*z) I by fun_prop)
        (fun _ ht => in_disk_sub hz (Ioc_subset_Icc_self ht))
      have h₂ := hg.continuousOn.comp
        (show ContinuousOn (fun t : ℝ => (t:ℂ)*z) I by fun_prop)
        (fun _ ht => in_disk hz (Ioc_subset_Icc_self ht))
      exact (h₁.mul h₂).congr fun _ ht => ite_eq_left ⟨hz,ht⟩
    · exact continuousOn_const.congr fun _ _ => ite_eq_right (fun h => hz h.1)
  have hd (t : ℝ) : DifferentiableOn ℂ (fun z => H z t) B := by
    by_cases ht : t ∈ I
    · have h₁ := hf.differentiableOn.comp
        (show DifferentiableOn ℂ (fun z : ℂ => ((1-t:ℝ):ℂ)*z) B by fun_prop)
        (fun _ hz => in_disk_sub hz (Ioc_subset_Icc_self ht))
      have h₂ := hg.differentiableOn.comp
        (show DifferentiableOn ℂ (fun z : ℂ => (t:ℂ)*z) B by fun_prop)
        (fun _ hz => in_disk hz (Ioc_subset_Icc_self ht))
      exact (h₁.mul h₂).congr fun _ hz => ite_eq_left ⟨hz,ht⟩
    · exact (differentiableOn_const _).congr fun _ _ => ite_eq_right (fun h => ht h.2)
  have h : AnalyticOnNhd ℂ (fun z => ∫ t in I, H z t) B := by
    refine analytic_integral_on isOpen_ball hm hd ?_
    intro z hz
    refine ⟨fun _ => C*D,integrable_const _,B,isOpen_ball.mem_nhds hz,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro w hw
    rw [show H w t = _ from ite_eq_left (show w ∈ B ∧ t ∈ I from ⟨hw,ht⟩),norm_mul]
    exact mul_le_mul (hF _ (in_disk_sub hw (Ioc_subset_Icc_self ht)))
      (hG _ (in_disk hw (Ioc_subset_Icc_self ht))) (norm_nonneg _) hC
  exact h.congr isOpen_ball (fun _ hz =>
    setIntegral_congr_fun measurableSet_Ioc (fun _ ht => ite_eq_left ⟨hz,ht⟩))

/-- `lem:flat`. The analytic convolution agrees with its straight-segment
formula at every order, before any cutoff on the positive real axis. -/
theorem conv_analytic (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (j : ℕ) :
    AnalyticOnNhd ℂ (conv F (j+1)) (ball (0:ℂ) R) := by
  induction j with
  | zero => simpa only [Nat.zero_add,conv_one] using hf
  | succ j ih =>
    have hG (z) (hz : z ∈ ball (0:ℂ) R) :
        ‖conv F (j+1) z‖ ≤ C^(j+1) * R^j / j.factorial := by
      rw [mem_ball,dist_zero_right] at hz
      exact (conv_bound hC hF j z (by simpa [mem_ball] using hz)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity)) (by positivity))
    have ha := segment_analytic hC hf ih hF hG
    rw [show conv F (j+1+1) = _ from funext (conv_succ F j)]
    exact (show AnalyticOnNhd ℂ (fun z : ℂ => z) (ball (0:ℂ) R)
      from fun _ _ => analyticAt_id).mul ha

theorem conv_continuous (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (j : ℕ) :
    ContinuousOn (conv F (j+1)) (ball (0:ℂ) R) :=
  (conv_analytic hC hf hF j).continuousOn

end CLRT.Volterra
