module

public import CLRT.FisherMass
public import CLRT.FisherReflect
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}

open Conditional (gaussian)
open Rates

def exponent : ℝ := 1/8192

theorem exponent_pos : 0 < exponent := by unfold exponent; norm_num

private theorem bad_bound (ha : a^2 ≤ b^2) (ht : b^2/1024 ≤ t) :
    b^4 * 2 ≤ (2*16384^2) * exp (-exponent*a^2) * exp (t/4) := by
  have he : b^2 ≤ 16384 * exp (b^2/16384) := by linarith [add_one_le_exp (b^2/16384)]
  have hh := pow_le_pow_left₀ (sq_nonneg b) he 2
  rw [mul_pow,sq (exp _),← exp_add,← pow_mul] at hh
  rw [mul_assoc (2*_),← exp_add]
  have hi : b^2/16384 + b^2/16384 ≤ -exponent*a^2 + t/4 := by unfold exponent;linarith
  have he' := exp_le_exp.mpr hi
  norm_num at hh
  linarith only [hh,he']

private theorem front_scale (hb : b ≠ 0) (a C t : ℝ) :
    b^4 * (16 * front a b C t)^2 =
      16^2 * (64*t+4*C)^2 * exp (a^2/4+32*C) := by
  unfold front
  rw [mul_pow,mul_pow,sq (exp _),← exp_add,
    show a^2/8+16*C+(a^2/8+16*C) = a^2/4+32*C by ring]
  field_simp

private theorem front_bound (hb : b ≠ 0) (a : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    b^4 * (16 * front a b C t)^2 ≤
      16^2 * (1024+4*C)^2 * exp (32*C) * exp (a^2/4) * exp (t/4) := by
  have he : 64*t+4*C ≤ (1024+4*C) * exp (t/8) := by
    have h := add_one_le_exp (t/8)
    linarith [mul_le_mul_of_nonneg_left h hC,mul_nonneg hC ht]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 64*t+4*C) he 2
  rw [mul_pow,sq (exp _),← exp_add,show t/8+t/8=t/4 by ring] at hh
  rw [front_scale hb,exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 16^2)) (by positivity : 0 ≤ exp (a^2/4)*exp (32*C))).trans_eq ?_
  ring

private theorem coeff_bound (a : ℝ) :
    a^2 * exp (-(a^2)/2) * exp (a^2/4) ≤ 8 * exp (-exponent*a^2) := by
  have he : a^2 ≤ 8 * exp (a^2/8) := by linarith [add_one_le_exp (a^2/8)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [mul_assoc 8,mul_assoc 8,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by unfold exponent; linarith [sq_nonneg a])) (by norm_num)

private def goodK (C z B : ℝ) :=
  2 * (2/z) * (16^2 * (1024+4*C)^2 * exp (32*C)) * B * 8

private theorem good_bound {z B : ℝ} (hb : b ≠ 0) (a : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hz : 0 < z) (hB : 0 ≤ B) :
    b^4 * (2 * exp (-(a^2)/2) * (2/z * a^2 * (16*front a b C t)^2 * B)) ≤
      goodK C z B * exp (-exponent*a^2) * exp (t/4) := by
  let L := 16^2 * (1024+4*C)^2 * exp (32*C)
  calc
    _ = 2 * (2/z) * B * a^2 * exp (-(a^2)/2) * (b^4 * (16 * front a b C t)^2) := by ring
    _ ≤ 2 * (2/z) * B * a^2 * exp (-(a^2)/2) *
        (L * exp (a^2/4) * exp (t/4)) :=
      mul_le_mul_of_nonneg_left (front_bound hb a hC ht) (by positivity)
    _ = 2 * (2/z) * B * L * (a^2 * exp (-(a^2)/2) * exp (a^2/4)) * exp (t/4) := by ring
    _ ≤ 2 * (2/z) * B * L * (8 * exp (-exponent*a^2)) * exp (t/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_bound a)
        (by unfold L; positivity)) (exp_pos _).le
    _ = _ := by unfold L goodK; ring

/-- Conditional version of `eq:fisher` for invariant tests and constant weights,
with a Gaussian-integrable envelope for the error in the second column. -/
theorem conditional_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ : Test (Columns (n+2)), invariant ψ →
      ∀ (a b : ℝ), a ≠ 0 → b ≠ 0 → a^2 ≤ b^2 →
      ∀ (u t : Fin (n+2) → ℝ), colSq u = 1 →
      let φ := (clrtLevel n hα).1
      let T := b • u + t
      conditionalRejection ψ T = conditionalRejection φ T →
        b^4 * pair ψ φ u a T ≤ K * exp (-exponent*a^2) * exp (colSq t/4) := by
  let B := ∫ d, exp (d/4) ∂chiSqLaw (n+1)
  have hB : 0 ≤ B := integral_nonneg fun _ => (exp_pos _).le
  let C := knownCritical n α 0
  have hC : 0 < C := critical_positive n hα _
  have hz := (zStar_spec hα).1
  refine ⟨max (goodK C (zStar hα) B) (2*16384^2),lt_max_of_lt_right (by norm_num),?_⟩
  intro ψ hψ a b ha hb hab u t hu φ T hs
  by_cases ht : colSq t ≤ b^2/1024
  · have hq : 0 < colSq T :=
      lt_of_lt_of_le (by positivity) (good_angle b hb u t hu ht).1
    let c := knownCritical n α (colSq T)
    have hφ : invariant φ := invariant_data (knownRule n hα)
    have ht₀ : 0 ≤ colSq t := by unfold colSq; positivity
    obtain ⟨hi,he⟩ := pair_eq ψ φ T u a c hψ hφ hu hq hs
    obtain ⟨hg,hg'⟩ := projected_strip_bound (n+1) a b hC.le ht₀ hz
      (zstar_below n hα (colSq T)) (lineUnit T) (lineUnit_unit T hq)
    have hh := integral_mono hi hg (fun S => local_pair n hα ψ ha hb u t S hu ht)
    rw [he]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hh.trans hg') (by positivity)) (by positivity)).trans ?_
    exact (good_bound hb a hC.le ht₀ hz hB).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (exp_pos _).le) (exp_pos _).le)
  · exact (mul_le_mul_of_nonneg_left (pair_le_two _ _ _ _ _) (by positivity)).trans
      ((bad_bound hab (le_of_not_ge ht)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (exp_pos _).le) (exp_pos _).le))

end CLRT.Fisher

