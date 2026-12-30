module

public import CLRT.AnnulusCriticalNoise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centered Gaussian moments and parity for the quadratic weight in `sec:rapid`. -/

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

def raw (m j i : ℕ) (Z : Noise n) := colSq Z ^ i * (2 * Z 0)^(j-i) * score m Z

def moment (n m j i : ℕ) := ∫ Z : Noise n, raw m j i Z ∂gaussian 0

theorem raw_meas (n m j i : ℕ) : Measurable (raw (n:=n) m j i) := by
  unfold raw score colSq
  by_cases h₀ : m = 0
  · simp only [h₀,ite_true]; fun_prop
  by_cases h₁ : m = 1
  · simp only [h₁,one_ne_zero,ite_false,ite_true]; fun_prop
  simp only [h₀,h₁,ite_false]
  fun_prop


theorem raw_int (n m j i : ℕ) : Integrable (raw (n:=n) m j i) (gaussian 0) := by
  apply (envelope_power n (i+(j-i)+1)).mono' (raw_meas _ _ _ _).aestronglyMeasurable
  filter_upwards with Z
  obtain ⟨h₀,_,h₂⟩ := envelope_sq Z
  have h₁ : |2*Z 0| ≤ envelope Z := by
    rw [abs_mul,abs_of_nonneg zero_le_two,envelope]; linarith
  have h₃ : colSq Z ≤ envelope Z := by unfold envelope; linarith
  rw [raw,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg h₀,pow_succ,pow_add]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ h₀ h₃ _)
    (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (by positivity)
    (pow_nonneg (h₀.trans h₃) _)) (score_bound _ _) (abs_nonneg _)
    (mul_nonneg (pow_nonneg (h₀.trans h₃) _) (pow_nonneg (h₀.trans h₃) _))


theorem moment_parity (n : ℕ) (hm : m ≤ 2) (hi : i ≤ j)
    (he : (j+i)%2 ≠ m%2) : moment n m j i = 0 := by
  have hs : ∀ Z : Noise n, score m (-Z) = (-1:ℝ)^m * score m Z := by
    intro Z
    interval_cases m <;> norm_num [score]
  have ho : Odd (j-i+m) := Nat.odd_iff.mpr (by omega)
  have hneg (Z : Noise n) : raw m j i (-Z) = -raw m j i Z := by
    have hc : colSq (-Z) = colSq Z := by simp [colSq]
    have hn : (-1:ℝ)^(j-i)*(-1)^m = -1 := by rw [←pow_add,ho.neg_one_pow]
    rw [raw,raw,hc,hs,Pi.neg_apply,mul_neg,neg_pow]
    linear_combination (colSq Z ^ i * (2 * Z 0)^(j-i) * score m Z) * hn
  have hg : (gaussian (0:Noise n)).map Neg.neg = gaussian 0 :=
    rotate_gaussian (LinearIsometryEquiv.neg ℝ (E:=Vec (n+2)))
  have hq : moment n m j i = -moment n m j i := by
    unfold moment
    conv_lhs => rw [← hg,integral_map measurable_neg.aemeasurable
      (raw_meas n m j i).aestronglyMeasurable]
    simp only [hneg,integral_neg]
  linarith


open ProbabilityTheory

theorem coord_second (n : ℕ) : (∫ Z : Noise n, Z 0 ^2 ∂gaussian 0) = 1 := by
  have he : (gaussian (0 : Noise n)).map (Function.eval 0) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin (n+2) => gaussianReal 0 1) 0).map_eq
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at hv
  have hh : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by simpa using hv
  rw [←he,integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)] at hh
  exact hh

theorem moment_base (n : ℕ) : moment n 0 0 0 = 1 := by simp [moment,raw,score]

theorem moment_linear (n : ℕ) : moment n 1 1 0 = 2 := by
  have he (Z : Noise n) : raw 1 1 0 Z = 2 * Z 0^2 := by simp [raw,score]; ring
  rw [moment,funext he,integral_const_mul,coord_second,mul_one]

theorem moment_centered (n : ℕ) : moment n 2 0 0 = 0 := by
  have hi : Integrable (fun Z : Noise n => Z 0 ^ 2) (gaussian 0) :=
    Integrable.of_integral_ne_zero (by rw [coord_second]; exact one_ne_zero)
  have he (Z : Noise n) : raw 2 0 0 Z = Z 0^2-1 := by norm_num [raw,score]
  rw [moment,funext he,integral_sub hi (integrable_const _),coord_second]
  simp

end Critical
end CLRT.Annulus

