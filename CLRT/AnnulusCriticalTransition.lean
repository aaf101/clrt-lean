module

public import CLRT.AnnulusCriticalLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Controlling the quadratic weight throughout the taper transition in `sec:rapid`. -/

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

theorem linear_formula (n m : ℕ) (U : ℝ → ℝ) (x h : ℝ) :
    approximationMean n m 1 U x h =
    moment n m 0 0 * U x + h * (moment n m 1 0 * (x * deriv U x / 2)) +
      h^2 * (moment n m 1 1 * (x * deriv U x / 2)) := by
  rw [approximation_collect]
  norm_num [Finset.sum_range_succ,degree,term,euler]
  ring


private theorem base_scaled (n : ℕ) (hm : m ≤ 2) (t : ℝ) :
    |t^m * moment n m 0 0| ≤ 1 := by
  interval_cases m
  · simp [moment_base]
  · rw [moment_parity n (by decide : 1 ≤ 2) le_rfl (by decide)]
    simp
  · simp [moment_centered]

private theorem first_scaled (n : ℕ) (hm : m ≤ 2) (ht : 1 ≤ t) :
    |t^m * (1/t) * moment n m 1 0| ≤ 2 := by
  have ht₀ := zero_lt_one.trans_le ht
  interval_cases m
  · rw [moment_parity n (by decide : 0 ≤ 2) (by decide : 0 ≤ 1) (by decide)]; norm_num
  · rw [moment_linear,pow_one,mul_one_div,div_self ht₀.ne']; norm_num
  · rw [moment_parity n (by decide : 2 ≤ 2) (by decide : 0 ≤ 1) (by decide)]; norm_num

private theorem second_scaled (hm : m ≤ 2) (ht : 1 ≤ t) :
    |t^m * (1/t)^2| ≤ 1 := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [abs_of_pos (by positivity),div_pow,one_pow,mul_one_div,div_le_one (by positivity)]
  exact pow_le_pow_right₀ ht hm


theorem linear_uniform (n : ℕ) (hm : m ≤ 2) (hu : RegularProfile ν U) :
    ∃ K : ℝ, 0 < K ∧ ∀ x > 0, ∀ l > 0, ∀ t ≥ (1:ℝ),
      |t^m * approximationMean n m 1 (window U l) x (1/t)| * x^ν ≤ K := by
  obtain ⟨A,hA,ha⟩ := hu.tapered_uniform 0
  obtain ⟨C,hC,hc⟩ := window_deriv hu
  simp only [iteratedDeriv_zero,Nat.add_zero] at ha
  refine ⟨A+2*(C/2)+|moment n m 1 1| * (C/2),by positivity,fun x hx l hl t ht => ?_⟩
  let D := x * deriv (window U l) x / 2
  have hd : |D| * x^ν ≤ C / 2 := by
    unfold D
    rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linear_combination (hc l hl x hx)/2
  have he : t^m * approximationMean n m 1 (window U l) x (1/t) =
      t^m * moment n m 0 0 * window U l x +
      t^m * (1/t) * moment n m 1 0 * D +
      (t^m * (1/t)^2 * moment n m 1 1) * D := by
    rw [linear_formula]; unfold D; ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) (pow_pos hx _).le).trans
  rw [add_mul,add_mul,abs_mul,abs_mul (t^m * (1/t) * _),abs_mul (t^m * (1/t)^2 * _),
    abs_mul (t^m * (1/t)^2),mul_assoc,mul_assoc,mul_assoc _ |D|]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (mul_le_of_le_one_left (by positivity) (base_scaled n hm t)).trans (ha l hl x hx.le)
  · exact mul_le_mul (first_scaled n hm ht) hd (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (second_scaled hm ht)) hd
      (by positivity) (abs_nonneg _)


/-- On and beyond the taper transition region, each heat-scale derivative has
the same uniform power envelope, as required in `sec:rapid`. -/
theorem heat_transition (n m : ℕ) (hm : m ≤ 2) (hf : RegularProfile (n+1) U) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ≥ (2:ℝ), ∀ x ≥ (1/2:ℝ), ∀ l > 0,
    |heatScale n m U B l x| * x^(n+1) ≤ C := by
  obtain ⟨K,hK,h⟩ := transition_error hf
  obtain ⟨M,hM,hh⟩ := linear_uniform n hm hf
  let P := K * ∫ Z : Noise n, envelope Z ^ ((n+1+2)+1) ∂gaussian 0
  refine ⟨max P 0 + M,by positivity,fun B hB x hx l hl => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hB₀ : 0 < B := by linarith
  have ht : 1 ≤ B*x := by nlinarith
  have ht₀ := zero_lt_one.trans_le ht
  let d := approximationMean n m 1 (window U l) x (1/(B*x))
  let H := iteratedDeriv m (heat n (scaled U B l)) (B*x)
  have hi : |H-d| * x^(n+1) ≤ P * (1/(B*x))^2 := by
    apply integrated_error n m hm hf.smooth.continuous hK hB₀ hx₀ hl
    intro Z
    rw [strength_shift ht₀]
    exact h B hB x hx l hl _ _ (envelope_one Z)
      (shift_bound ⟨by positivity,(div_le_one ht₀).mpr ht⟩ Z)
  have hl₁ : |(B*x)^m * (H-d)| * x^(n+1) ≤ max P 0 := by
    rw [abs_mul,abs_of_pos (pow_pos ht₀ _),mul_assoc]
    apply (mul_le_mul_of_nonneg_left (hi.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) (sq_nonneg _))) (pow_pos ht₀ m).le).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (le_max_right _ _) ((le_abs_self _).trans (second_scaled hm ht))
  change |(B*x)^m * H| * x^(n+1) ≤ _
  rw [show (B*x)^m * H = (B*x)^m * (H-d) + (B*x)^m * d by ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos hx₀ _).le).trans
  rw [add_mul]
  exact add_le_add hl₁ (hh x hx₀ l hl _ ht)

end Critical
end CLRT.Annulus

