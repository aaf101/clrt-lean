module

public import CLRT.LaplaceH
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! The initial values of H for the integration by parts in `lem:cal`. -/

@[expose] public section
noncomputable section
open Finset
namespace CLRT.Laplace

theorem monomial_succ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j n : ℕ) :
    iteratedDeriv (j+1) (fun z : ℂ => z^(n+1) * f z) 0 =
      ((j:ℂ)+1) * iteratedDeriv j (fun z : ℂ => z^n * f z) 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z^n * f z) 0 := (analyticAt_id.pow n).mul hf
  simp_rw [pow_succ',mul_assoc]
  rw [iteratedDeriv_fun_mul (by fun_prop) ha.contDiffAt, sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero, ite_eq_left rfl, mul_one, Nat.choose_one_right,
      Nat.succ_sub_one,Nat.cast_succ]
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
  · exact fun h => (h (mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ j)))).elim


private theorem below {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n j : ℕ) (hj : j < n) :
    iteratedDeriv j (fun z : ℂ => z^n * f z) 0 = 0 := by
  induction n generalizing j with
  | zero => exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j => rw [monomial_succ hf,ih _ (Nat.lt_of_succ_lt_succ hj),mul_zero]

private theorem first_two {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => z^n * f z) 0 = (n.factorial:ℂ) * f 0 ∧
    iteratedDeriv (n+1) (fun z : ℂ => z^n * f z) 0 = ((n+1).factorial:ℂ) * deriv f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [monomial_succ hf,ih.1,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc]
    · rw [monomial_succ hf,ih.2,Nat.factorial_succ (n+1),Nat.cast_mul,
        Nat.cast_succ (n+1),mul_assoc]

theorem H_vanish (n : ℕ) (c : ℂ) (hc : c ∈ Complex.slitPlane) (j : ℕ) (hj : j < n) :
    iteratedDeriv j (H n c) 0 = 0 :=
  below (factor_analytic n hc) n j hj

theorem H_lead (n : ℕ) (c : ℂ) (hc : c ∈ Complex.slitPlane) :
    iteratedDeriv n (H n c) 0 = G c :=
  (first_two (factor_analytic n hc) n).1.trans (factor_lead n c)

/-- `lem:cal`. The first term after the leading coefficient in H. -/
theorem H_first (n : ℕ) {c : ℝ} (hc : 0 < c) :
    iteratedDeriv (n+1) (H n c) 0 = -(((n:ℂ)+1)/2) * c * deriv G c :=
  (first_two (factor_analytic n (Complex.ofReal_mem_slitPlane.mpr hc)) n).2.trans
    (factor_first n hc)

end CLRT.Laplace
