module
public import CLRT.LaplaceComposeCalibration
import all CLRT.LaplaceProductConv
import all CLRT.LaplaceProductStep
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Exact Laplace multiplication for the zero extension in `lem:flat`. -/
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace CLRT.Laplace.HalfLine
open Volterra Singularity Kummer
variable {d t K N ρ : ℝ} {c : ℂ} {f g : ℂ → ℂ}

def zeroExtend (d : ℝ) (f : ℂ → ℂ) (z : ℂ) := if z.re ∈ Icc 0 d then f z else 0

def damp (t : ℝ) (f : ℂ → ℂ) (x : ℝ) := Complex.exp (-(t:ℂ)*x) * f x

theorem kernel_agrees (f : ℂ → ℂ) (a : ℕ → ℂ) (x : ℝ) (hx : x ∈ Icc 0 d) :
    Volterra.kernel (zeroExtend d f) a x = Volterra.kernel f a x := by
  have he (y : ℝ) (hy : y ∈ Icc 0 d) : zeroExtend d f y = f y := by simp [zeroExtend,hy]
  exact tsum_congr fun j => congrArg (a (j+1) * ·) (conv_agree he j x hx)


theorem vanish (f : ℂ → ℂ) (d : ℝ) (j : ℕ) {x : ℝ} (hx : x < 0) :
    conv (zeroExtend d f) (j+1) x = 0 := by
  induction j generalizing x with
  | zero => simp [conv_one,zeroExtend,hx.not_ge]
  | succ j ih =>
    rw [conv_succ]
    suffices h : (∫ u in Ioc (0:ℝ) 1, zeroExtend d f ((1-u:ℝ)*↑x) *
        conv (zeroExtend d f) (j+1) (u*(x:ℂ))) = 0 by rw [h,mul_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,ih (mul_neg_of_pos_of_neg hu.1 hx),mul_zero]

theorem step (d t : ℝ) (f : ℂ → ℂ) (j : ℕ) :
    damp t (conv (zeroExtend d f) (j+2)) =
      convolution (damp t (conv (zeroExtend d f) (j+1))) (damp t (zeroExtend d f))
        (ContinuousLinearMap.mul ℂ ℂ) := by
  let F := zeroExtend d f
  let G := conv F (j+1)
  funext x
  let H := fun y : ℝ => damp t G y * damp t F (x-y)
  change damp t (conv F (j+2)) x = ∫ y, H y
  have hs (y : ℝ) (hy : y ∉ Icc 0 x) : H y = 0 := by
    by_cases h : y < 0
    · simp [H,damp,G,F,vanish _ _ j h]
    · have hh : x-y < 0 := sub_neg.mpr (lt_of_not_ge fun hl => hy ⟨le_of_not_gt h,hl⟩)
      simp [H,damp,F,zeroExtend,(sub_neg.mp hh).not_ge]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  rcases lt_or_ge x 0 with hx|hx
  · simp [damp,F,vanish _ _ (j+1) hx,Icc_eq_empty_of_lt hx]
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) H x
  rw [zero_mul,one_mul,intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc] at h
  rw [← h,Complex.real_smul]
  simp only [H,show ∀ y : ℝ, x-y*x = (1-y)*x by intro y;ring]
  exact (W_convolution t F j x).symm

theorem base (hd : 0 ≤ d) (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d)) (t : ℝ) :
    Integrable (damp t (zeroExtend d f)) ∧
    (∫ x, damp t (zeroExtend d f) x) = LT t d f := by
  have he : damp t (zeroExtend d f) = (Icc 0 d).indicator (damp t f) := by
    ext x
    by_cases hx : x ∈ Icc 0 d <;> simp only [damp,zeroExtend,Complex.ofReal_re,indicator,hx]
    · simp
    · simp
  have hi : ContinuousOn (damp t f) (Icc 0 d) :=
    (show Continuous (fun x : ℝ => Complex.exp (-(t:ℂ)*x)) by fun_prop).continuousOn.mul hc
  rw [he,integral_indicator measurableSet_Icc,LT,intervalIntegral.integral_of_le hd,
    integral_Icc_eq_integral_Ioc]
  exact ⟨(hi.integrableOn_Icc).integrable_indicator measurableSet_Icc,rfl⟩

theorem mass (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K) :
    (∫ x, ‖damp t (zeroExtend d f) x‖) ≤ K/t := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  have hz (x : ℝ) (hx : x ∉ Ici (0:ℝ)) : ‖damp t (zeroExtend d f) x‖ = 0 := by
    simp [damp,zeroExtend,show ¬0 ≤ x from hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_Ici_eq_integral_Ioi]
  refine (setIntegral_mono_on (base hd hc t).1.norm.integrableOn
    (hi.const_mul K) measurableSet_Ioi ?_).trans ?_
  · intro x hx
    rw [damp,norm_mul,Complex.norm_exp,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.ofReal_re,
      mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simp only [zeroExtend,Complex.ofReal_re]
    split
    · exact hf x ‹_›
    · simpa only [norm_zero] using hK
  · rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht),mul_zero,Real.exp_zero]
    exact le_of_eq (by field_simp)

private theorem product_norm {F G : ℝ → ℂ} (hi : Integrable F) (hj : Integrable G) :
    (∫ x, ‖convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume x‖) ≤
      (∫ x, ‖F x‖) * (∫ x, ‖G x‖) := by
  refine (integral_mono (hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hj).norm
    (hi.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hj.norm) ?_).trans_eq
      (integral_convolution _ hi.norm hj.norm)
  intro x
  change ‖∫ y, F y * G (x-y)‖ ≤ ∫ y, ‖F y‖ * ‖G (x-y)‖
  simpa only [norm_mul] using norm_integral_le_integral_norm (fun y => F y * G (x-y)) (μ:=volume)

/-- `lem:flat`. There is no upper truncation of the sum of the convolution
arguments here. Only the individual factors vanish to the right of d. -/
theorem powers (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K) (j : ℕ) :
    let G := damp t (conv (zeroExtend d f) (j+1))
    Integrable G ∧ (∫ x, G x) = (LT t d f)^(j+1) ∧ (∫ x, ‖G x‖) ≤ (K/t)^(j+1) := by
  obtain ⟨hi,he⟩ := base hd hc t
  have hm := mass hd ht hK hc hf
  induction j with
  | zero => simpa only [Nat.zero_add,conv_one,pow_one] using And.intro hi (And.intro he hm)
  | succ j ih =>
    obtain ⟨hi',he',hm'⟩ := ih
    dsimp only
    rw [step,pow_succ _ (j+1),pow_succ (K/t) (j+1)]
    refine ⟨hi'.integrable_convolution _ hi,?_,(product_norm hi' hi).trans
      (mul_le_mul hm' hm (integral_nonneg fun _ => norm_nonneg _) (by positivity))⟩
    rw [integral_convolution _ hi' hi,he,he']
    rfl

end CLRT.Laplace.HalfLine
