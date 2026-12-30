module

public import CLRT.AnnulusCriticalPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integrated Taylor error for critical Gaussian averages in `sec:rapid`. -/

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

theorem integrated_error (n m : ℕ) (hm : m ≤ 2)
    (hc : Continuous U) {P : ℝ → ℝ} {K : ℝ} {j : ℕ}
    (hK : 0 < K) (hB : 0 < B) (hx : 0 < x) (hl : 0 < l)
    (he : ∀ Z : Noise n,
      |scaled U B l (strength (shifted (B*x) Z)) - approximation P N x (shift (1/(B*x)) Z)| *
        x^ν ≤ K * envelope Z ^ j * (1/(B*x))^(N+1)) :
    |iteratedDeriv m (heat n (scaled U B l)) (B*x) - approximationMean n m N P x (1/(B*x))|
      * x^ν ≤ K * (∫ Z : Noise n, envelope Z ^ (j+1) ∂gaussian 0) * (1/(B*x))^(N+1) := by
  let f := fun Z : Noise n => scaled U B l (strength (shifted (B*x) Z))
  let g := fun Z : Noise n => approximation P N x (shift (1/(B*x)) Z)
  obtain ⟨hi,hh⟩ := heat_score n hm hc hB hl (mul_pos hB hx)
  have hg := approximation_int n m N P x (1/(B*x))
  let d := fun Z : Noise n => f Z * score m Z - g Z * score m Z
  have hd : Integrable d (gaussian 0) := hi.sub hg
  rw [← hh,approximationMean,←integral_sub hi hg]
  change |∫ Z, d Z ∂gaussian 0| * x^ν ≤ _
  apply (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (pow_pos hx ν).le).trans
  rw [←integral_mul_const,←integral_const_mul,←integral_mul_const]
  apply integral_mono (hd.abs.mul_const _) (((envelope_power n (j+1)).const_mul K).mul_const _)
  intro Z
  change |f Z * score m Z - g Z * score m Z| * x^ν ≤ _
  rw [←sub_mul,abs_mul,mul_right_comm]
  have h₁ := mul_le_mul (he Z) (score_bound m Z) (abs_nonneg _) (by
    have := envelope_one Z; positivity)
  exact h₁.trans_eq (by dsimp; ring)


theorem integrated_approx (n m N : ℕ) (hm : m ≤ 2) (hu : RegularProfile ν U) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
      |iteratedDeriv m (heat n (scaled U B l)) (B*x) - approximationMean n m N U x (1/(B*x))|
      * x^ν ≤ C * (1/(B*x))^(N+1) := by
  obtain ⟨K,hK,h⟩ := approx_global hu N
  let M := K * ∫ Z : Noise n, envelope Z ^ (ν+(N+1)+1) ∂gaussian 0
  refine ⟨max 1 M,by positivity,fun B hB x hx l hl => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hB₀ : 0 < B := by linarith
  have hl₀ : 0 < l := by linarith
  have ht : 1 ≤ B*x := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ M) (by positivity))
  apply integrated_error n m hm hu.smooth.continuous hK hB₀ hx₀ hl₀
  intro Z
  rw [strength_shift (by positivity)]
  exact h B hB x hx l hl _ _ (envelope_one Z)
    (shift_bound ⟨by positivity,(div_le_one (by positivity)).mpr ht⟩ Z)


theorem collect_loss (n m N : ℕ) (hu : RegularProfile ν U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x > 0, ∀ h ∈ Icc (0:ℝ) 1,
    |approximationMean n m N U x h - ∑ r ∈ range (N+1), h^r * degree n m N r U x|
      * x^ν ≤ C * h^(N+1) := by
  choose K hK hk using fun r => (degree_regular n m N r hu).uniform 0
  simp only [iteratedDeriv_zero,Nat.add_zero] at hk
  let C := ∑ r ∈ range N, K (N+1+r)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => (hK _).le)
  refine ⟨C+1,by positivity,fun x hx h hh => ?_⟩
  have hp := hh.1
  rw [approximation_collect, show 2*N+1 = N+1+N by omega,
    Finset.sum_range_add,add_sub_cancel_left]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_pos hx _).le).trans
  unfold C
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (pow_nonneg hp _),mul_assoc,mul_comm (K _)]
  exact mul_le_mul (pow_le_pow_of_le_one hp hh.2 (by omega))
    (hk _ x hx.le) (by positivity) (by positivity)

end Critical
end CLRT.Annulus

