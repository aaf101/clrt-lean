module

public import CLRT.AnnulusCriticalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian average expansions and their leading coefficients in `sec:rapid`. -/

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

private theorem skipped (n N : ℕ) (hm : m ≤ 2) (U : ℝ → ℝ) (x h : ℝ) :
    (∑ i ∈ range m, h^i * degree n m N i U x) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi₀ := Finset.mem_range.mp hi
  by_cases hp : i%2 = m%2
  · have hi' : i = 0 := by omega
    have hm' : m = 2 := by omega
    rw [hi',hm',degree_zero,moment_centered,zero_mul,mul_zero]
  rw [degree_parity n N i hm hp,mul_zero]

private theorem parity_pairs (f : ℕ → ℝ) (hf : ∀ j, f (2*j+1) = 0) (J : ℕ) :
    ∑ i ∈ range (2*J), f i = ∑ j ∈ range J, f (2*j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,hf,add_zero,ih,
      Finset.sum_range_succ]


theorem parity_series (n J : ℕ) (hm : m ≤ 2) (U : ℝ → ℝ) (x t : ℝ) :
    let N := 2*J+m+1
    ∑ r ∈ range (N+1), (1/t)^r * degree n m N r U x =
      (1/t)^m * ∑ i ∈ range (J+1), (1/t^2)^i * degree n m N (2*i+m) U x := by
  intro N
  let f := fun j => (1/t)^(m+j) * degree n m N (m+j) U x
  have hp : ∀ j, f (2*j+1) = 0 := by
    intro j
    unfold f
    rw [degree_parity n N _ hm (by omega),mul_zero]
  rw [show N+1 = m + 2*(J+1) by unfold N; omega,Finset.sum_range_add,
    skipped n N hm,zero_add]
  change (∑ i ∈ range (2*(J+1)), f i) = _
  rw [parity_pairs _ hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [pow_add,pow_mul,div_pow (1:ℝ) t 2,one_pow,Nat.add_comm m,mul_assoc]


private theorem normalize {z d e c C t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    (he : |z-e| * w ≤ c * (1/t)^(2*J+m+1+1))
    (hd : |e-(1/t)^m*d| * w ≤ C * (1/t)^(2*J+m+1+1)) :
    |t^m*z - d| * w ≤ (c+C)*(1/t^2)^(J+1) := by
  have hh := (mul_le_mul_of_nonneg_right (abs_sub_le z e ((1/t)^m*d)) hw)
  rw [add_mul] at hh
  have h := mul_le_mul_of_nonneg_left (hh.trans (add_le_add he hd)) (pow_pos ht m).le
  rw [←mul_assoc,← abs_of_pos (pow_pos ht m),←abs_mul,mul_sub,
    ←mul_assoc (t^m),←mul_pow,mul_one_div,div_self ht.ne',one_pow,one_mul,abs_of_pos (pow_pos ht m)] at h
  apply h.trans_eq
  rw [←add_mul,show 2*J+m+1+1 = m + 2*(J+1) by omega,pow_add,pow_mul,
    div_pow (1:ℝ) t 2,one_pow,div_pow,one_pow]
  field_simp


/-- The three heat averages in `sec:rapid`, uniformly for t = Bx in the interior
of the tapered region. Odd coefficients vanish by Gaussian symmetry. -/
theorem heat_series (n J m : ℕ) (hm : m ≤ 2) : HeatSeries n J m := by
  let N := 2*J+m+1
  refine ⟨fun j => degree n m N (2*j+m),fun j _ hf => degree_regular _ _ _ _ hf,
    fun f _ x => ⟨fun hm₀ => ?_,fun hm₁ => ?_⟩,fun f hf => ?_⟩
  · simp [hm₀,degree_zero,moment_base]
  · rw [hm₁]
    exact degree_linear n (by unfold N; omega) f x
  obtain ⟨c,hc,he⟩ := integrated_approx n m N hm hf
  obtain ⟨C,hC,hd⟩ := collect_loss n m N hf
  refine ⟨c+C,add_pos hc hC,fun B hB x hx l hl => ?_⟩
  have hx₀ : 0 < x := by linarith
  have ht : 1 ≤ B*x := by nlinarith
  have hh := hd x hx₀ (1/(B*x)) ⟨by positivity,(div_le_one (by positivity)).mpr ht⟩
  rw [show (∑ r ∈ range (N+1), _ ) = _ from parity_series n J hm f x (B*x)] at hh
  exact normalize (zero_lt_one.trans_le ht) (pow_pos hx₀ _).le
    (he B hB x hx l hl) hh

end Critical
end CLRT.Annulus

