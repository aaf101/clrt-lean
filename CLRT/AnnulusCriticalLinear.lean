module

public import CLRT.AnnulusCriticalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform first order approximation on the transition annulus in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

namespace Critical
open Conditional (gaussian)
open Expansion (Noise)
open Finset (range)
variable {n m i j N : ℕ} {h t l : ℝ}

private theorem first_taylor (hc : ContDiff ℝ ∞ U) (x y : ℝ) :
    ∃ z ∈ uIcc x y, U y - (U x + (y-x)*deriv U x) =
      iteratedDeriv 2 U z * (y-x)^2 / 2 := by
  rcases eq_or_ne x y with he|he
  · exact ⟨x,left_mem_uIcc,by simp [he]⟩
  obtain ⟨z,hz,hh⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) he ((hc.of_le (by simp)).contDiffOn)
  have ha (j : ℕ) := iteratedDerivWithin_eq_iteratedDeriv (n:=j) (uniqueDiffOn_uIcc he)
    ((hc.of_le (by simp)).contDiffAt) left_mem_uIcc
  rw [taylor_within_apply, Finset.sum_range_succ,Finset.sum_range_one,ha,ha] at hh
  refine ⟨z,uIoo_subset_uIcc_self hz,?_⟩
  norm_num [iteratedDeriv_succ, Nat.factorial] at hh ⊢
  exact hh


private theorem radius_delta {v : ℝ} (hv : |v| ≤ 1/2) :
    1/2 ≤ √(1+v) ∧ |√(1+v)-1| ≤ |v| ∧ |√(1+v)-1-v/2| ≤ |v|^2/2 := by
  have hp : 0 < 1+v := by linarith [(abs_le.mp hv).1]
  have h₀ : 1/2 ≤ √(1+v) := le_sqrt_of_sq_le (by linarith [(abs_le.mp hv).1])
  have he := sq_sqrt hp.le
  have h₁ : |√(1+v)-1| ≤ |v| := by
    apply (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ √(1+v)+1 by linarith)).trans
    rw [←abs_of_nonneg (by linarith : 0 ≤ √(1+v)+1),←abs_mul,
      show (√(1+v)-1)*(√(1+v)+1) = v by nlinarith]
  refine ⟨h₀,h₁,?_⟩
  rw [show √(1+v)-1-v/2 = -(√(1+v)-1)^2/2 by nlinarith,
    abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

theorem approximation_one (U : ℝ → ℝ) (x v : ℝ) :
    approximation U 1 x v = U x + v * (x * deriv U x / 2) := by
  simp [approximation,Finset.sum_range_succ,euler]
  left; ring


theorem local_estimate {v M : ℝ} (hc : ContDiff ℝ ∞ U) (hx : 0 < x)
    (hv : |v| ≤ 1/2) (h₁ : |deriv U x| * x^(ν+1) ≤ M)
    (h₂ : ∀ z ≥ x/2, |iteratedDeriv 2 U z| * z^(ν+2) ≤ C) :
    |U (x*√(1+v)) - approximation U 1 x v| * x^ν ≤ (2^(ν+2)*C+M)/2 * |v|^2 := by
  obtain ⟨hq,hp,hd⟩ := radius_delta hv
  obtain ⟨z,hz,he⟩ := first_taylor hc x (x*√(1+v))
  have hz₀ : x/2 ≤ z := by
    rcases mem_uIcc.mp hz with ha|ha <;> nlinarith
  have he' : U (x * √(1+v)) - approximation U 1 x v =
      (iteratedDeriv 2 U z * x^2 * (√(1+v)-1)^2)/2 +
      deriv U x * x * (√(1+v)-1-v/2) := by
    rw [approximation_one]
    linear_combination he
  rw [he']
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos hx _).le).trans
  rw [add_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,
    abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hz₁ : 0 < z := by linarith
  have ha : |iteratedDeriv 2 U z| * x^(ν+2) ≤ 2^(ν+2) * C := by
    have hh := pow_le_pow_left₀ hx.le (show x ≤ 2*z by linarith) (ν+2)
    rw [mul_pow] at hh
    apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₂ z hz₀) (by positivity)
  have hb := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 2) ha (by positivity) (by positivity)
  have hd' := mul_le_mul hd h₁ (by positivity) (by positivity)
  linear_combination hb/2 + hd'




private theorem far_estimate {v Y M : ℝ} (hx : 0 < x) (hxY : x ≤ Y)
    (ht : 1 ≤ Y) (hh : 1 ≤ h) (hv : |v| ≤ h) (hM : 0 < M)
    (hb : ∀ t, |U t| ≤ M) (h₁ : |deriv U x| * x^(ν+1) ≤ C) :
    |U (x*√(1+v)) - approximation U 1 x v| * x^ν ≤
      (2*M+C) * Y^ν * h^2 := by
  rw [approximation_one]
  have hh₀ := zero_lt_one.trans_le hh
  have hy := one_le_pow₀ (n:=ν) ht
  have hC := (show 0 ≤ |deriv U x| * x^(ν+1) by positivity).trans h₁
  apply (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add le_rfl (abs_add_le _ _))) (pow_pos hx _).le).trans
  rw [add_mul,add_mul,abs_mul,abs_div,abs_mul,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ : ∀ y, |U y| * x^ν ≤ M * Y^ν * h^2 := by
    intro y
    exact (mul_le_mul (hb y) (pow_le_pow_left₀ hx.le hxY ν) (by positivity) hM.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))
  have h₃ : |v| * (x * |deriv U x| / 2) * x^ν ≤ C * Y^ν * h^2 := by
    have h₄ := mul_le_mul hv h₁ (by positivity) hh₀.le
    have h₅ : h*C ≤ C*Y^ν*h^2 := by
      rw [mul_comm h]
      exact mul_le_mul (le_mul_of_one_le_right hC hy) (by nlinarith) hh₀.le (by positivity)
    exact (show _ ≤ h*C by rw [pow_succ] at h₄; nlinarith only [h₄,mul_nonneg hh₀.le hC]).trans h₅
  linear_combination h₂ (x*√(1+v)) + h₂ x + h₃


def window (U : ℝ → ℝ) (l x : ℝ) := taper l x * U x

theorem window_deriv (hu : RegularProfile ν U) :
    ∃ M : ℝ, 0 < M ∧ ∀ l > 0, ∀ x > 0,
      |deriv (window U l) x| * x^(ν+1) ≤ M := by
  obtain ⟨M,hM,h⟩ := hu.tapered_uniform 1
  exact ⟨M,hM,fun l hl x hx => by simpa [iteratedDeriv_succ] using! h l hl x hx.le⟩

theorem transition_error (hu : RegularProfile ν U) :
    ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l > 0,
    ∀ v Y : ℝ, 1 ≤ Y → 2*|v| ≤ (1/(B*x))*Y →
      |scaled U B l (B*x*√(1+v)) - approximation (window U l) 1 x v| * x^ν ≤
        K * Y^(ν+2) * (1/(B*x))^2 := by
  obtain ⟨M,hM,hm⟩ := bounded hu
  obtain ⟨C,hC,hc⟩ := window_deriv hu
  obtain ⟨D,hD,hd⟩ := hu.tapered_uniform 2
  let K := max ((2^(ν+2)*D+C)/2) (2*M+C)
  refine ⟨K,by unfold K; positivity,fun B hB x hx l hl v Y hY hv => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hB₀ : 0 < B := by linarith
  have hY₀ := zero_lt_one.trans_le hY
  let z := 1/(B*x)*Y
  have hz' : |v| ≤ z := by unfold z; linarith [abs_nonneg v]
  have he : scaled U B l (B*x*√(1+v)) = window U l (x*√(1+v)) := by
    unfold scaled window taper
    rw [mul_assoc B x,mul_div_cancel_left₀ _ hB₀.ne',
      mul_div_mul_left _ _ hB₀.ne']
  rw [he,show K * Y^(ν+2) * (1/(B*x))^2 = K * Y^ν * z^2 by unfold z; rw [pow_add]; ring]
  rcases le_or_gt |v| (1/2) with hv₁|hv₁
  · have hs : ContDiff ℝ ∞ (window U l) := (taper_smooth l).mul hu.smooth
    apply (local_estimate (C:=D) hs hx₀ hv₁ (hc l hl x hx₀)
      (fun y hy => hd l hl y (by linarith))).trans
    exact mul_le_mul ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hY)))
      (pow_le_pow_left₀ (abs_nonneg v) hz' _) (sq_nonneg _)
      (by unfold K; positivity)
  · have hz : 1 ≤ z := by unfold z; linarith
    have hxy : x ≤ Y := by
      have hh := hz
      unfold z at hh
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
      nlinarith
    have hw (y : ℝ) : |window U l y| ≤ M := by
      rw [window,abs_mul,abs_of_nonneg (taper_range _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (taper_range _ _).2).trans (hm _)
    apply (far_estimate hx₀ hxy hY hz hz' hM hw (hc l hl x hx₀)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg hY₀.le _)) (sq_nonneg _)

end Critical
end CLRT.Annulus

