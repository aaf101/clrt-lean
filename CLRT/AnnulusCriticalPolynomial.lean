module

public import CLRT.AnnulusCriticalMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating and collecting the critical Gaussian polynomial in `sec:rapid`. -/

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

def term (n m j i : ℕ) (U : ℝ → ℝ) (x : ℝ) :=
  ((j.choose i:ℝ) * moment n m j i / j.factorial) * euler U j x

def degree (n m N r : ℕ) (U : ℝ → ℝ) (x : ℝ) :=
  ∑ j ∈ range (N+1), ∑ i ∈ range (j+1), if j+i = r then term n m j i U x else 0

def approximationMean (n m N : ℕ) (U : ℝ → ℝ) (x h : ℝ) :=
  ∫ Z : Noise n, approximation U N x (shift h Z) * score m Z ∂gaussian 0

private theorem binomial (m j : ℕ) (Z : Noise n) (h : ℝ) :
    shift h Z ^ j * score m Z =
    ∑ i ∈ range (j+1), h^(j+i) * (j.choose i:ℝ) * raw m j i Z := by
  rw [shift,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow,mul_pow,← pow_mul,raw,show j+i = 2*i+(j-i) by
    have := Finset.mem_range.mp hi; omega,pow_add]
  ring


private theorem polynomial_component (n m j : ℕ) (U : ℝ → ℝ) (x h : ℝ) :
    let f := fun Z : Noise n => (shift h Z)^j * (euler U j x / j.factorial) * score m Z
    Integrable f (gaussian 0) ∧
      (∫ Z, f Z ∂gaussian 0) = ∑ i ∈ range (j+1), h^(j+i) * term n m j i U x := by
  let c := fun i => (euler U j x / j.factorial) * (h^(j+i) * (j.choose i:ℝ))
  intro f
  have he : f = fun Z : Noise n => ∑ i ∈ range (j+1), c i * raw m j i Z := by
    funext Z
    unfold f c
    rw [mul_comm ((shift h Z)^j),mul_assoc,binomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hi := fun i (_ : i ∈ range (j+1)) => (raw_int n m j i).const_mul (c i)
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,← moment,term]
  unfold c
  ring


theorem approximation_int (n m N : ℕ) (U : ℝ → ℝ) (x h : ℝ) :
    Integrable (fun Z : Noise n => approximation U N x (shift h Z) * score m Z) (gaussian 0) := by
  simp only [approximation,Finset.sum_mul]
  exact integrable_finsetSum _ fun j _ => (polynomial_component n m j U x h).1

theorem approximation_collect (n m N : ℕ) (U : ℝ → ℝ) (x h : ℝ) :
    approximationMean n m N U x h =
      ∑ r ∈ range (2*N+1), h^r * degree n m N r U x := by
  simp only [approximationMean,approximation,Finset.sum_mul,degree,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => (polynomial_component n m j U x h).1), Finset.sum_comm
    (s := range (2*N+1))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(polynomial_component n m j U x h).2, Finset.sum_comm (s := range (2*N+1))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (j+i),ite_eq_left rfl]
  · intro r _ hr; simp [Ne.symm hr]
  · have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    simp only [Finset.mem_range]
    omega


theorem degree_regular (n m N r : ℕ) (h : RegularProfile ν U) :
    RegularProfile ν (degree n m N r U) := by
  apply regular_profile_sum
  intro j _
  apply regular_profile_sum
  intro i _
  by_cases he : j+i = r
  · simp only [he,ite_true]
    exact (euler_regular h j).const_mul _
  · simp only [he,ite_false]
    exact regular_zero.profile_class ν

theorem degree_parity (n N r : ℕ) (hm : m ≤ 2) (hp : r%2 ≠ m%2) (U : ℝ → ℝ) (x : ℝ) :
    degree n m N r U x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro i hi
  split
  next he =>
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [term,moment_parity n hm hij (by rw [he]; exact hp),mul_zero,zero_div,zero_mul]
  · rfl


theorem degree_zero (n m N : ℕ) (U : ℝ → ℝ) (x : ℝ) :
    degree n m N 0 U x = moment n m 0 0 * U x := by
  rw [degree,Finset.sum_eq_single 0]
  · simp [term,euler]
  · intro j _ hj
    exact Finset.sum_eq_zero fun i _ => by simp [hj]
  · simp

theorem degree_linear (n : ℕ) (hN : 1 ≤ N) (U : ℝ → ℝ) (x : ℝ) :
    degree n 1 N 1 U x = x*deriv U x := by
  rw [degree,Finset.sum_eq_single 1]
  · norm_num [Finset.sum_range_succ,term,euler,moment_linear]
    ring
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [show j+i ≠ 1 by omega]
  · simp [show N ≠ 0 by omega]

end Critical
end CLRT.Annulus

