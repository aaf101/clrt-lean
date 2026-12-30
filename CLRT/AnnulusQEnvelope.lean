module

public import CLRT.AnnulusQShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform integration across the taper transition in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

open MeasureTheory Tail Real ABC
variable {B t d C K X : ℝ} {j N M : ℕ}

def priced (n j m : ℕ) (C B X : ℝ) (p : Columns (n+2)) :=
  C/B^j * B^(n+1+2) * shell n (B^m/2) X p

theorem priced_nonneg (n j m : ℕ) (hC : 0 < C) (hB : 0 < B) (X : ℝ)
    (p : Columns (n+2)) : 0 ≤ priced n j m C B X p :=
  mul_nonneg (by positivity) (shell_nonneg n (by positivity) X p)

theorem priced_int (n j m : ℕ) (C : ℝ) (hB : 0 < B) (X : ℝ) :
    Integrable (priced n j m C B X) (reference (n+2)) :=
  (shell_int n (by positivity) X).const_mul _

theorem priced_total (n j m N : ℕ) (hC : 0 < C) (hj : n+1+2+N+1 ≤ j+m) :
    ∀ᶠ B : ℝ in atTop, ∀ X ≥ B^m/2,
      (∫ p, priced n j m C B X p ∂reference (n+2)) ≤ 1/B^N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*C*spatialFactor n)]
    with B hB hC' X hX
  have hb := zero_lt_one.trans_le hB
  unfold priced
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (shell_integral n (by positivity) hX)
    (by positivity)).trans
  have he : C/B^j*B^(n+1+2)*(spatialFactor n*(1/(B^m/2))) =
      (2*C*spatialFactor n)*B^(n+1+2)/B^(j+m) := by rw [pow_add B j m]; field_simp
  rw [he,div_le_div_iff₀ (by positivity) (by positivity),one_mul, mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_right hC' (by positivity)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hB hj


private theorem scalar_price (n : ℕ) (hB : 0 < B) (ht : 0 < t)
    (hd : d ∈ Icc 0 (B^2)) {F : ℝ} (hF : |F| * (t/B)^(n+1) ≤ K) :
    |d/t^2 * F| ≤ K * B^(n+1+2) * (1/t^(n+1+2)) := by
  rw [abs_mul,abs_of_nonneg (div_nonneg hd.1 (sq_nonneg _))]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd.2 (sq_nonneg t)) (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hF (pow_nonneg hB.le _)) (by positivity))
  exact le_of_eq (by rw [div_pow,pow_add B (n+1),pow_add t (n+1)]; field_simp)

theorem inside_price (n J : ℕ) (hB : 0 < B) {p : Columns (n+2)}
    (hp : strength p.2 ∈ Icc (B/2) X) (hd : d ∈ Icc 0 (B^2)) {F : ℝ}
    (hF : |F| * (strength p.2/B)^(n+1+2) ≤ C * (1/B^2)^(J+1)) :
    |d/(strength p.2)^2 * F| ≤ priced n (2*(J+1)) 1 (4*C) B X p := by
  have hx : 1/2 ≤ strength p.2 / B := by rw [le_div_iff₀ hB]; linarith [hp.1]
  have ht : 0 < strength p.2 := (half_pos hB).trans_le hp.1
  rw [priced,pow_one,shell_eq hp]
  apply scalar_price n hB ht hd
  have hh : 1 ≤ 4*(strength p.2/B)^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ |F| * (strength p.2/B)^(n+1) by positivity)
  rw [div_pow (1:ℝ) (B^2),one_pow,mul_one_div] at hF
  rw [pow_mul,mul_div_assoc]
  rw [pow_add] at hF
  linarith only [hu,hF]

theorem outside_price (n M : ℕ) (hB : 0 < B) {p : Columns (n+2)}
    (hp : strength p.2 ∈ Icc (B^M/2) X) (hd : d ∈ Icc 0 (B^2)) {F : ℝ}
    (hF : |F| * (strength p.2/B)^(n+1) ≤ C) :
    |d/(strength p.2)^2 * F| ≤ priced n 0 M C B X p := by
  have ht : 0 < strength p.2 := (half_pos (pow_pos hB M)).trans_le hp.1
  rw [priced,shell_eq hp,pow_zero,div_one]
  exact scalar_price n hB ht hd hF

end Critical
end CLRT.Annulus
