module
public import CLRT.WindowUniform

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Uniform radial Taylor remainder on bounded complex disks (`eq:calibration-large`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Wide
open Scale
variable {x r K A d t : ℝ} {w z : ℂ}

local notation "F" => radialCDF 0

theorem taylor (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℂ, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖F y - F x - deriv F x * (y-x)‖ ≤ K * ‖y-x‖^2 ∧
      ‖deriv F y - deriv F x‖ ≤ K * ‖y-x‖ ∧ ‖deriv F x‖ ≤ K := by
  let S := closedBall (0:ℂ) r
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (f:=deriv (deriv F)) (fun z _ => (radialCDF_analytic 0 z).deriv.deriv.continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn
    (f:=deriv F) (fun z _ => (radialCDF_analytic 0 z).deriv.continuousAt.continuousWithinAt)
  let K := max 1 (max B D)
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K,hk,?_⟩
  intro x y hx hy
  have hx' : x ∈ S := mem_closedBall_zero_iff.mpr hx
  have hy' : y ∈ S := mem_closedBall_zero_iff.mpr hy
  have hd (u : ℂ) (hu : u ∈ S) : ‖deriv F u - deriv F x‖ ≤ K * ‖u-x‖ :=
    (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun p _ => (radialCDF_analytic 0 p).deriv.differentiableAt)
      (fun p hp => (hB p hp).trans (le_max_of_le_right (le_max_left _ _))) hx' hu
  refine ⟨?_,hd y hy',(hD x hx').trans (le_max_of_le_right (le_max_right _ _))⟩
  let G := fun p => F p - deriv F x * (p-x)
  have hG (p : ℂ) : HasDerivAt G (deriv F p - deriv F x) p := by
    simpa [G] using! ((radialCDF_analytic 0 p).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id' p).sub_const x).const_mul (deriv F x)))
  have h := ((convex_closedBall (0:ℂ) r).inter (convex_closedBall x ‖y-x‖)
      ).norm_image_sub_le_of_norm_deriv_le (fun p _ => (hG p).differentiableAt)
        (C:=K * ‖y-x‖) (fun p hp => by
          rw [(hG p).deriv]
          exact (hd p hp.1).trans (mul_le_mul_of_nonneg_left
            (by simpa only [mem_closedBall,dist_eq_norm] using hp.2) hk.le))
        (show x ∈ _ from ⟨hx',mem_closedBall_self (norm_nonneg _)⟩)
        (show y ∈ _ from ⟨hy',by rw [mem_closedBall,dist_eq_norm]⟩)
  simpa only [G,sub_self,mul_zero,sub_zero,sub_right_comm,sq,mul_assoc] using h

private theorem root_error (ht : 0 ≤ t) :
    |Real.sqrt (1-t)-1| ≤ t ∧ |Real.sqrt (1-t)-1+t/2| ≤ t^2 := by
  have h := Real.sqrt_nonneg (1-t)
  have hs : Real.sqrt (1-t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [abs_le,abs_le]
  rcases le_total 1 t with he|he
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> nlinarith⟩
  have he' := Real.sq_sqrt (sub_nonneg.mpr he)
  have hp : 1-Real.sqrt (1-t) ≤ t := by nlinarith
  have hb := pow_le_pow_left₀ (sub_nonneg.mpr hs) hp 2
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> nlinarith⟩

def linear (z : ℂ) := deriv (radialCDF 0) z * z / 2

theorem radial_error (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ t : ℝ, 0 ≤ t →
      ‖F (z * (Real.sqrt (1-t) : ℂ)) - F z + linear z * t‖ ≤ K * t^2 := by
  obtain ⟨C,hC,h⟩ := taylor r
  refine ⟨C*r^2+C*r,by positivity,?_⟩
  intro z hz t ht
  let s := Real.sqrt (1-t)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have h₁ : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h₂ : ‖z * (s:ℂ)‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans hz
  obtain ⟨he,_,hd⟩ := h z _ hz h₂
  obtain ⟨ha,hb⟩ := root_error ht
  have hi : ‖z * (s:ℂ) - z‖ ≤ r*t := by
    rw [← mul_sub_one, norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul hz ha (abs_nonneg _) hr.le
  have hj : ‖deriv F z * z * ((s:ℂ) - 1 + t/2)‖ ≤ C*r*t^2 := by
    rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul hd hz (norm_nonneg _) hC.le) hb (abs_nonneg _) (by positivity)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hi 2) hC.le)
  rw [show F (z * (s:ℂ)) - F z + linear z * t =
    (F (z * (s:ℂ)) - F z - deriv F z * (z * (s:ℂ) - z)) +
      deriv F z * z * ((s:ℂ) - 1 + t/2) by unfold linear; ring]
  exact (norm_add_le _ _).trans ((add_le_add he' hj).trans_eq (by ring))
end CLRT.Wide
