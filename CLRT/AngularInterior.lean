module

public import CLRT.AngularInteriorDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.RCLike.Sqrt
import CLRT.SectorContourDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normal convergence of the angular series before and after
integration by parts, and identification of its original sum in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Kummer

variable {v R C L : ℝ}

private theorem divide_majorant {Y : ℝ} {x : ℂ} (j : ℕ)
    (hx : ‖x‖ ≤ C*Y^j*j.factorial) :
    ‖x / ((ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ))‖ ≤
      C * ((2*Y)^j / j.factorial) := by
  rw [norm_div, norm_mul, Complex.norm_natCast]
  have hd := mul_le_mul_of_nonneg_right (half_pochhammer_lower j)
    (show 0 ≤ (j.factorial:ℝ) by positivity)
  refine (div_le_div_of_nonneg_left (norm_nonneg x) (by positivity) hd).trans ?_
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

/-- `lem:angular`. The transformed series converges normally on
each smaller disk, uniformly for parameters in the prescribed range. -/
theorem interior_bound (hv : 0 < v) (hR : v < R) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ {s : ℂ} {f : ℕ → ℂ → ℂ}, ‖s+1/2‖ ≤ 1 →
      (∀ j, AnalyticOnNhd ℂ (f j) (closedBall 0 R)) →
      (∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ C*L^j) →
      ∀ j, ∀ x ∈ closedBall (0:ℂ) v, ‖interior s f j x‖ ≤ u j := by
  obtain ⟨K,_,h⟩ := iterD_bound hv hR
  refine ⟨_,(Real.summable_pow_div_factorial (2*(L*K))).mul_left C,?_⟩
  intro s f hs hf hb j x hx
  have hs' : ‖s‖ ≤ (j:ℝ)+2 := by
    have h₁ := norm_sub_le (s+1/2) (1/2:ℂ)
    rw [add_sub_cancel_right, norm_div, norm_one, Complex.norm_ofNat] at h₁
    linarith [Nat.cast_nonneg (α := ℝ) j]
  apply divide_majorant
  rw [mul_pow, ← mul_assoc C]
  exact h j j le_rfl s hs' _ _ (by positivity) (hf j) (hb j) x hx

/-- `lem:angular`. Normal convergence before integration by parts holds
on the full disk, uniformly for bounded frequencies. -/
theorem rawTerm_bound (hR : 0 ≤ R) (hC : 0 ≤ C) (hL : 0 ≤ L) (Z : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ {z : ℂ} {f : ℕ → ℂ → ℂ}, ‖z‖ ≤ Z →
      (∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖f j x‖ ≤ C*L^j) →
      ∀ j, ∀ x ∈ closedBall (0:ℂ) R, ‖rawTerm z f j x‖ ≤ u j := by
  refine ⟨_,(Real.summable_pow_div_factorial (2*((Z*R)*L))).mul_left C,?_⟩
  intro z f hz hb j x hx
  have hZ := (norm_nonneg z).trans hz
  have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
  apply divide_majorant
  rw [norm_mul,norm_pow,norm_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hz hx' (norm_nonneg _) hZ) j) (hb j x hx) (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (show 1 ≤ (j.factorial:ℝ) by
    exact_mod_cast Nat.factorial_pos j))
  rw [mul_pow]
  exact le_of_eq (by ring)

private theorem even_factorial (j : ℕ) :
    ((2*j).factorial:ℂ) =
      4^j * ((ascPochhammer ℂ j).eval (1/2) * (j.factorial:ℂ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ (2*j),
      Nat.cast_mul, Nat.cast_mul, ih, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The original expansion in `lem:angular` is independent of the
choice of square root in the hyperbolic cosine. -/
theorem rawTerm_cosh_of_sq (z X : ℂ) (a : ℂ → ℂ) (x : ℂ) {y : ℂ}
    (hy : y^2 = 4 * (z*x*(X*(1-x)))) :
    HasSum (fun j => rawTerm z (fun k w => a w * (X*(1-w))^k) j x)
      (a x * Complex.cosh y) := by
  apply ((Complex.hasSum_cosh y).mul_left (a x)).congr_fun
  intro j
  dsimp only [rawTerm]
  rw [pow_mul,hy,mul_pow (4:ℂ),even_factorial]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)), mul_pow (z*x)]
  ring

/-- `lem:angular`. Pointwise summation of the original series, valid
also when the argument of the square root vanishes. -/
theorem rawTerm_cosh (z X : ℂ) (a : ℂ → ℂ) (x : ℂ) :
    HasSum (fun j => rawTerm z (fun k w => a w * (X*(1-w))^k) j x)
      (a x * Complex.cosh (2 * Complex.sqrt (z*x*(X*(1-x))))) := by
  apply rawTerm_cosh_of_sq
  rw [mul_pow, Sector.sqrt_sq]
  ring

end CLRT.Kummer
