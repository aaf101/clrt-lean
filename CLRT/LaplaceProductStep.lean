module

public import CLRT.LaplaceProductConv
public import CLRT.VolterraTriangleWeighted
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One truncated Laplace convolution

The square of integration splits at ξ+r=d. The lower triangle
is the transform of the convolution. On the upper triangle the
product of exponential weights is at most exp(-td).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Laplace
open Volterra

variable {d t K G : ℝ} {f g : ℂ → ℂ}

private def W (t : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(t:ℂ)*x) * f x

private theorem W_continuous (t : ℝ) (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d)) :
    ContinuousOn (W t f) (Icc 0 d) := by
  have h : Continuous (fun x : ℝ => Complex.exp (-(t:ℂ)*x)) := by fun_prop
  exact h.continuousOn.mul hc

private theorem W_mul (t : ℝ) (g f : ℂ → ℂ) (ξ r : ℝ) :
    W t g ξ * W t f r = Complex.exp (-(t:ℂ)*↑(ξ+r)) * (f r * g ξ) := by
  rw [W,W,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

private theorem W_convolution (t : ℝ) (f : ℂ → ℂ) (j : ℕ) (η : ℝ) :
    (η:ℂ) * (∫ u in (0:ℝ)..1, W t (conv f (j+1)) (u*η) * W t f ((1-u)*η)) =
      W t (conv f (j+2)) η := by
  simp_rw [W_mul,show ∀ u : ℝ, u*η + (1-u)*η = η by intro u; ring]
  rw [W,conv_succ,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    mul_left_comm]
  simp only [Complex.ofReal_mul]

private theorem LT_convolution (hd : 0 ≤ d) (t : ℝ)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d)) (j : ℕ) :
    (∫ ξ in (0:ℝ)..d, W t (conv f (j+1)) ξ * LT t (d-ξ) f) =
      LT t d (conv f (j+2)) := by
  let F (ξ r : ℝ) := W t (conv f (j+1)) ξ * W t f r
  have h₁ := (W_continuous t (conv_continuous hc j)).comp
    (s := Icc 0 d ×ˢ Icc (0:ℝ) d) continuousOn_fst (fun _ h => h.1)
  have h₂ := (W_continuous t hc).comp
    (s := Icc (0:ℝ) d ×ˢ Icc 0 d) continuousOn_snd (fun _ h => h.2)
  have hF : ContinuousOn (Function.uncurry F) (lagTriangle d) :=
    (h₁.mul h₂).mono (lagTriangle_subset d)
  have he := triangle_integral hd (hF.integrableOn_compact (compact_lagTriangle d))
  simp_rw [F,intervalIntegral.integral_const_mul,W_convolution] at he
  exact he

private theorem tail_product (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hg : ∀ x ∈ Icc (0:ℝ) d, ‖g x‖ ≤ G)
    {ξ r : ℝ} (hξ : ξ ∈ Icc 0 d) (hr : r ∈ Ioc (d-ξ) d) :
    ‖W t g ξ * W t f r‖ ≤ Real.exp (-t*d) * (K * G) := by
  have hr₀ : 0 ≤ r := (sub_nonneg.mpr hξ.2).trans hr.1.le
  have hsum : d ≤ ξ+r := by linarith [hr.1]
  rw [W_mul,norm_mul,norm_mul,Complex.norm_exp,← Complex.ofReal_neg,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr ht)))
    (mul_le_mul (hf _ ⟨hr₀,hr.2⟩) (hg _ hξ) (norm_nonneg _) hK)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le

private theorem tail_inner (ht : 0 ≤ t) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hg : ∀ x ∈ Icc (0:ℝ) d, ‖g x‖ ≤ G)
    (ξ : ℝ) (hξ : ξ ∈ Icc 0 d) :
    ‖W t g ξ * LT t d f - W t g ξ * LT t (d-ξ) f‖ ≤ Real.exp (-t*d) * (K*G) * d := by
  have hd := hξ.1.trans hξ.2
  have hdξ := sub_nonneg.mpr hξ.2
  have hξd := sub_le_self d hξ.1
  have hi : IntervalIntegrable (W t f) volume 0 d :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hd]; exact W_continuous _ hc)
  have hj : IntervalIntegrable (W t f) volume 0 (d-ξ) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hdξ]
      exact (W_continuous _ hc).mono (Icc_subset_Icc le_rfl hξd))
  rw [← mul_sub]
  change ‖W t g ξ * ((∫ r in (0:ℝ)..d, W t f r) - ∫ r in (0:ℝ)..d-ξ, W t f r)‖ ≤ _
  rw [intervalIntegral.integral_interval_sub_left hi hj,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-t*d)*(K*G)) ?_).trans ?_
  · intro r hr
    rw [uIoc_of_le hξd] at hr
    exact tail_product ht hK hf hg hξ hr
  · rw [sub_sub_cancel,abs_of_nonneg hξ.1]
    exact mul_le_mul_of_nonneg_left hξ.2 (by positivity)

private theorem LT_primitive (hd : 0 ≤ d) (t : ℝ)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d)) :
    ContinuousOn (fun ξ : ℝ => LT t (d-ξ) f) (Icc 0 d) := by
  have hi : IntegrableOn (W t f) (uIcc 0 d) := by
    rw [uIcc_of_le hd]
    exact (W_continuous t hc).integrableOn_Icc
  have h := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hd] at h
  exact h.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hξ => ⟨sub_nonneg.mpr hξ.2,sub_le_self _ hξ.1⟩)

/-- `lem:cal`. One step of truncated Laplace multiplication leaves only
the upper triangle of the square, with exponential damping exp(-td). -/
theorem LT_step (hd : 0 ≤ d) (ht : 0 ≤ t) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (j : ℕ) (hg : ∀ x ∈ Icc (0:ℝ) d, ‖conv f (j+1) x‖ ≤ G) :
    ‖LT t d (conv f (j+1)) * LT t d f - LT t d (conv f (j+2))‖ ≤
      Real.exp (-t*d) * (K*G) * d^2 := by
  have h₁ := W_continuous t (conv_continuous hc j)
  have hi : IntervalIntegrable (fun ξ => W t (conv f (j+1)) ξ * LT t d f) volume 0 d :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hd]; exact h₁.mul continuousOn_const)
  have hj : IntervalIntegrable (fun ξ => W t (conv f (j+1)) ξ * LT t (d-ξ) f) volume 0 d :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hd]; exact h₁.mul (LT_primitive hd t hc))
  have he : LT t d (conv f (j+1)) * LT t d f =
      ∫ ξ in (0:ℝ)..d, W t (conv f (j+1)) ξ * LT t d f :=
    (intervalIntegral.integral_mul_const _ _).symm
  rw [he,← LT_convolution hd t hc j,← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-t*d)*(K*G)*d) ?_).trans_eq ?_
  · intro ξ hξ
    rw [uIoc_of_le hd] at hξ
    exact tail_inner ht hK hG hc hf hg _ (Ioc_subset_Icc_self hξ)
  · rw [sub_zero,abs_of_nonneg hd,sq,mul_assoc]

end CLRT.Laplace
