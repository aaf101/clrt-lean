module

public import CLRT.KummerSeriesDefs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kummer convergence on bounded parameter and argument sets

For bounded s, each factor in the quotient of rising factorials
is bounded by 1 + 2‖s‖. The remaining exponential series controls
absolute and uniform convergence, including at terminating parameters.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace CLRT.Kummer

private theorem norm_half (j : ℕ) : ‖(j:ℂ)+1/2‖ = (j:ℝ)+1/2 := by
  simpa using (Complex.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1/2))

private theorem factor_bound {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (j : ℕ) :
    ‖s + j‖ ≤ (1+2*S) * ((j:ℝ)+1/2) := by
  have h := (norm_nonneg s).trans hs
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem coeff_bound {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (j : ℕ) :
    ‖coeff s j‖ * j.factorial ≤ (1+2*S)^j := by
  have hS := (norm_nonneg s).trans hs
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    have he := congrArg norm (coeff_succ s j)
    simp only [norm_mul,norm_half] at he
    have hn : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
      simpa using (Complex.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1))
    rw [hn] at he
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (j:ℝ)+1/2)).mp
    calc
      _ = ‖coeff s j‖ * ‖s + j‖ * j.factorial := by rw [← he]; ring
      _ ≤ ‖coeff s j‖ * ((1+2*S) * ((j:ℝ)+1/2)) * j.factorial :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (factor_bound hs j) (norm_nonneg _)) (by positivity)
      _ = (‖coeff s j‖ * j.factorial) * (1+2*S) * ((j:ℝ)+1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih
        (by positivity)) (by positivity)

/-- `lem:angular`. Uniform exponential-series majorant on a product
of disks of radii S and X. -/
theorem term_bound {s x : ℂ} {S X : ℝ} (hs : ‖s‖ ≤ S) (hx : ‖x‖ ≤ X) (j : ℕ) :
    ‖coeff s j * x^j‖ ≤ ((1+2*S)*X)^j / j.factorial := by
  rw [norm_mul,norm_pow,mul_pow,le_div_iff₀ (by positivity : (0:ℝ) < j.factorial),
    mul_right_comm]
  exact mul_le_mul (coeff_bound hs j) (pow_le_pow_left₀ (norm_nonneg _) hx j)
    (by positivity) (by have := (norm_nonneg _).trans hs; positivity)

/-- `lem:angular`. Absolute convergence holds at every parameter
and every argument, without a restriction on the signs. -/
theorem summable_M (s x : ℂ) : Summable (fun j => coeff s j * x^j) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ((1+2*‖s‖)*‖x‖))
    (term_bound le_rfl le_rfl)

/-- `lem:angular`. Joint uniform convergence on arbitrary bounded
sets of parameters and arguments. -/
theorem uniform_M (S X : ℝ) :
    TendstoUniformlyOn (fun N (p : ℂ × ℂ) => ∑ j ∈ Finset.range N, coeff p.1 j * p.2^j)
      (Function.uncurry M) atTop {p : ℂ × ℂ | ‖p.1‖ ≤ S ∧ ‖p.2‖ ≤ X} :=
  tendstoUniformlyOn_tsum_nat (f := fun j (p : ℂ × ℂ) => coeff p.1 j * p.2^j)
    (Real.summable_pow_div_factorial ((1+2*S)*X))
    (fun j _ h => term_bound h.1 h.2 j)

end CLRT.Kummer
