module
public import CLRT.AnnulusCoefficient
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Actual Taylor coefficients of the limiting mixture in Appendix F.1. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus


private theorem w_step (z a : ℝ) (j : ℕ) {w : ℝ} (hw : w < 1) :
    HasDerivAt (fun v : ℝ => coeff z j (a*√(1-v))/(1-v)^j)
      (((j:ℝ)+1)*coeff z (j+1) (a*√(1-w))/(1-w)^(j+1)) w := by
  have ht := sub_pos.mpr hw
  have hs := Real.sqrt_pos.mpr ht
  have h := (hasDerivAt_id' w).const_sub 1
  have hd := (h.sqrt ht.ne').const_mul a
  have h₁ := (analytic z j _).differentiableAt.hasDerivAt.comp w hd
  have h₂ : HasDerivAt (fun v : ℝ => (1-v)^j) (-((j:ℝ)*(1-w)^j)/(1-w)) w := by
    convert h.pow j using 1
    cases j with
    | zero => simp
    | succ j => simp [pow_succ]; field_simp
  convert h₁.div h₂ (pow_ne_zero j ht.ne') using 1
  · rfl
  simp only [coeff,Function.comp_apply]
  rw [pow_succ]
  field_simp
  linear_combination -a * deriv (coeff z j) (a * √(1-w)) * (Real.sq_sqrt ht.le)

theorem deriv_coeff (z a : ℝ) (j : ℕ) {w : ℝ} (hw : w < 1) :
    iteratedDeriv j (fun v : ℝ => Scalar.ratio (a*√(1-v)) z - 1) w =
      j.factorial * (coeff z j (a*√(1-w))/(1-w)^j) := by
  induction j generalizing w with
  | zero => simp [coeff]
  | succ j ih =>
    have he : iteratedDeriv j (fun v : ℝ => Scalar.ratio (a*√(1-v)) z - 1) =ᶠ[𝓝 w]
        (fun v : ℝ => j.factorial * (coeff z j (a*√(1-v))/(1-v)^j)) :=
      (gt_mem_nhds hw).mono fun _ hx => ih hx
    rw [iteratedDeriv_succ,he.deriv_eq,((w_step z a j hw).const_mul _).deriv,Nat.factorial_succ]
    push_cast
    ring

/-- The D_j of `sec:rapid` are the coefficients for the original likelihood ratio. -/
theorem taylor (z a : ℝ) {j : ℕ} (hj : 0 < j) :
    coeff z j a =
      iteratedDeriv j (fun v : ℝ => Scalar.ratio (a*√(1-v)) z) 0 / j.factorial := by
  have hd := deriv_coeff z a j (w := 0) zero_lt_one
  have he : deriv (fun v : ℝ => Scalar.ratio (a*√(1-v)) z - 1) =
      deriv (fun v : ℝ => Scalar.ratio (a*√(1-v)) z) := funext fun _ => deriv_sub_const 1
  have hs : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  cases j with
  | zero => omega
  | succ j =>
    rw [iteratedDeriv_succ',he,←iteratedDeriv_succ'] at hd
    simpa using (eq_div_iff hs.ne').2 (by simpa only [sub_zero,Real.sqrt_one,mul_one,one_pow,
      div_one, mul_comm] using hd.symm :
      coeff z (j+1) a * (↑(j+1).factorial:ℝ) =
        iteratedDeriv (j+1) (fun v : ℝ => Scalar.ratio (a*√(1-v)) z) 0)

end CLRT.Annulus
