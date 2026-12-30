module

public import CLRT.AngularTransport
public import CLRT.KummerSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometric convergence of the angular density

In `lem:angular`, take absolute values before summing over each row.
The binomial bound controls the angular terms only by their size, even
if the original weights have both signs. A strict margin in the angle
absorbs the subexponential growth and a first derivative.
-/

@[expose] public section
noncomputable section
open Finset Set Filter Topology
namespace CLRT.Kummer

/-- `lem:angular`. The coefficients of the normalized density. -/
def B (s l c : ℂ) (w : ℕ → ℂ) := act (entry s l) (fun m => M (s+m) (l*c/2) * w m)

/-- `lem:angular`. The sum of the norms of the individual contributions
at each order, before cancellation. -/
def rowNorm (s l : ℂ) (b : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ range (n+1), ‖entry s l m (n-m) * b m‖

variable {s l : ℂ} {v ε C D L : ℝ} {b : ℕ → ℂ}

private theorem entry_row {n m : ℕ} (hm : m ≤ n)
    (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0) (hD : ‖l^(-s)‖ ≤ D) :
    ‖entry s l m (n-m)‖ * ‖l‖^n ≤ D * ↑(n.choose m) := by
  have hn := norm_ne_zero_iff.mpr hl
  have hh := binom_unit hs m (n-m)
  rw [Nat.add_sub_of_le hm, Nat.choose_symm hm] at hh
  rw [entry, Nat.add_sub_of_le hm, Complex.cpow_sub _ _ hl, Complex.cpow_natCast,
    norm_mul,norm_div,norm_pow,mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact mul_le_mul hD hh (norm_nonneg _) ((norm_nonneg _).trans hD)

private theorem majorize {m n : ℕ} (hm : m ≤ n) (hC : 0 < C)
    (hb : ∀ i : ℕ, ‖b i‖ ≤ C*Real.exp (C*Real.sqrt (i+1)+ε*i)) :
    ‖b m‖ ≤ C * Real.exp (C*Real.sqrt (n+1)) * (Real.exp ε)^m := by
  apply (hb m).trans
  rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (add_le_add_left (Nat.cast_le.mpr hm) _)) hC.le) _)) hC.le

/-- `lem:angular`. Absolute bound before absorbing the factor of
order exp(C √n), uniform in the scale and angular parameter. -/
theorem row_bound (hv : 0 ≤ v) (hC : 0 < C)
    (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0) (hD : ‖l^(-s)‖ ≤ D)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ C*Real.exp (C*Real.sqrt (m+1)+ε*m)) (n : ℕ) :
    rowNorm s l b n * (v * ‖l‖)^n ≤
      D*C * Real.exp (C*Real.sqrt (n+1)) * (v*(1+Real.exp ε))^n := by
  have hD' := (norm_nonneg _).trans hD
  let E := Real.exp (C*Real.sqrt (n+1))
  have h : rowNorm s l b n * ‖l‖^n ≤ D*C*E * (Real.exp ε+1)^n := by
    rw [rowNorm, Finset.sum_mul, add_pow, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [norm_mul, mul_right_comm]
    exact (mul_le_mul (entry_row hm' hs hl hD) (majorize hm' hC hb)
      (norm_nonneg _) (by positivity)).trans_eq (by unfold E; rw [one_pow]; ring)
  rw [mul_pow, mul_pow, add_comm (1:ℝ)]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h (pow_nonneg hv n)).trans_eq
    (by unfold E; ring))

private theorem absorb_root (C : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ((n:ℝ)+1)*Real.exp (C*Real.sqrt (n+1)) ≤
      (Real.exp (C^2/(4*δ)+2*δ)/δ) * (Real.exp (2*δ))^n := by
  have hp : 0 ≤ (n:ℝ)+1 := by positivity
  have hs : C * Real.sqrt (n+1) ≤ C^2/(4*δ)+δ*(n+1) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have h := sq_nonneg (C - 2*δ*Real.sqrt (n+1))
    nlinarith only [h, congrArg (fun x => 4*δ^2*x) (Real.sq_sqrt hp)]
  have hn : (n:ℝ)+1 ≤ Real.exp (δ*(n+1))/δ := by
    rw [le_div_iff₀ hδ]
    linarith only [Real.add_one_le_exp (δ*(n+1))]
  refine (mul_le_mul hn (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  rw [← Real.exp_natCast_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem choose_margin {θ : ℝ} (ht : θ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ Real.exp (2*δ)*θ < 1 := by
  have hc : ContinuousAt (fun x : ℝ => Real.exp (2*x)*θ) 0 := by fun_prop
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), Real.exp (2*x)*θ < 1 :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using ht))
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and hs).exists

/-- `lem:angular`. Uniform absolute geometric bound for the full row,
with a factor of n + 1 available for a derivative. -/
theorem act_geometric (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hC : 0 < C) (hD : 0 < D) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ {s l : ℂ} {b : ℕ → ℂ},
      ‖s+1/2‖ ≤ 1 → l ≠ 0 → ‖l^(-s)‖ ≤ D →
      (∀ m : ℕ, ‖b m‖ ≤ C*Real.exp (C*Real.sqrt (m+1)+ε*m)) →
      ∀ n : ℕ, ((n:ℝ)+1)*rowNorm s l b n*(v*‖l‖)^n ≤ K*ρ^n := by
  obtain ⟨δ,hδ,hθ⟩ := choose_margin ht
  refine ⟨_,⟨by positivity,hθ⟩,D*C*(Real.exp (C^2/(4*δ)+2*δ)/δ),by positivity,?_⟩
  intro s l b hs hl hD' hb n
  rw [mul_assoc, mul_pow (Real.exp (2*δ))]
  apply le_trans (mul_le_mul_of_nonneg_left (row_bound hv.le hC hs hl hD' hb n) (by positivity))
  have h := mul_le_mul_of_nonneg_left (absorb_root C hδ n)
    (show 0 ≤ D*C*(v*(1+Real.exp ε))^n by positivity)
  linarith only [h]

end CLRT.Kummer
