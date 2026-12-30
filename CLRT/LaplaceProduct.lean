module

public import CLRT.LaplaceProductStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A summable remainder for truncated Laplace products

In the j-th remainder, the lower convolution order is multiplied
by at most ρ/4. The factorial estimate allows the upper-triangle
contribution to grow at most geometrically with base ρ/2.
-/

@[expose] public section
noncomputable section

open Set
namespace CLRT.Laplace
open Volterra

/-- `lem:cal`. A geometric majorant for the discarded convolution tail. -/
def E (d ρ K : ℝ) (j : ℕ) : ℝ :=
  (K * (K * Real.exp (K*d/(ρ/2))) * d^2) / (ρ/4) * (ρ/2)^j

variable {t d ρ K : ℝ} {f : ℂ → ℂ}

theorem E_nonneg (hd : 0 < d) (hρ : 0 < ρ) (hK : 0 ≤ K) (j : ℕ) :
    0 ≤ E d ρ K j := by
  unfold E
  positivity

/-- `lem:cal`. The truncation bound remains summable after applying
the inverse powers of the Cauchy radius. -/
theorem E_summable (d K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Summable (fun j => E d ρ K j / ρ^j) := by
  have h : ρ/2/ρ = 1/2 := by rw [div_right_comm,div_self hρ.ne']
  simp only [E,mul_div_assoc,← div_pow,h]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

private theorem E_recursion (hρ : 0 < ρ) (d K : ℝ) (j : ℕ) :
    E d ρ K j * (ρ/4) +
      K * (K * Real.exp (K*d/(ρ/2)) * (ρ/2)^j) * d^2 = E d ρ K (j+1) := by
  let B := K * (K * Real.exp (K*d/(ρ/2))) * d^2
  have hs : E d ρ K j * (ρ/4) = B * (ρ/2)^j := by
    rw [E,mul_right_comm,div_mul_cancel₀ _ (by positivity : ρ/4 ≠ 0)]
  have hn : E d ρ K (j+1) = E d ρ K j * (ρ/4) + E d ρ K j * (ρ/4) := by
    rw [E,E,pow_succ]
    ring
  rw [hn,hs]
  unfold B
  ring

/-- `lem:cal`. Replacing a power of the truncated Laplace transform
by the truncated transform of its convolution power has exponentially
small error. The bound is summable after coefficient extraction by
`E_summable`. -/
theorem LT_product (hd : 0 < d) (ht : 0 ≤ t) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hs : ‖LT t d f‖ ≤ ρ/4) (j : ℕ) :
    ‖LT t d f ^ (j+1) - LT t d (conv f (j+1))‖ ≤ Real.exp (-t*d) * E d ρ K j := by
  induction j with
  | zero =>
    rw [Nat.zero_add,pow_one,conv_one,sub_self,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (E_nonneg hd hρ hK _)
  | succ j ih =>
    have hg := conv_geometric hK hf (show 0 < ρ/2 by positivity) j
    have hs' := LT_step hd.le ht hK (by positivity) hc hf j hg
    rw [pow_succ _ (j+1),← E_recursion hρ d K j]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (LT t d (conv f (j+1)) * LT t d f) _
      ).trans ?_
    rw [← sub_mul,norm_mul]
    refine (add_le_add (mul_le_mul ih hs (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (E_nonneg hd hρ hK _))) hs').trans_eq ?_
    ring

end CLRT.Laplace
