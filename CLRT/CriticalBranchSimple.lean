module

public import CLRT.KummerBranchLocal
public import CLRT.KummerSeriesDerivative
public import CLRT.KummerSigns
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simplicity of the limiting Kummer zero at the threshold in `sec:rapid`. -/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
namespace CLRT.Kummer

private def term (j : ℕ) (r : ℂ) := coeff r j * (1/2:ℂ)^j

private theorem derivable_term (j : ℕ) : Differentiable ℂ (term j) :=
  ((ascPochhammer ℂ j).differentiable.div_const _).mul_const _

private theorem term_step (j : ℕ) (r : ℂ) :
    term (j+1) r * ((j+1)*(2*j+1):ℂ) = term j r * (r+j) := by
  unfold term
  rw [pow_succ]
  linear_combination ((1/2:ℂ)^j) * coeff_succ r j

private theorem term_one (r : ℂ) : term 1 r = r := by
  simpa [show term 0 r = 1 by simp [term,coeff_zero]] using term_step 0 r

private theorem term_zero (j : ℕ) : term (j+2) (-1) = 0 := by
  induction j with
  | zero =>
    have h := term_step 1 (-1)
    norm_num at h
    exact h
  | succ j ih =>
    have h := term_step (j+2) (-1)
    rw [ih,zero_mul] at h
    refine (mul_eq_zero.mp h).resolve_right ?_
    norm_cast

private theorem deriv_step (j : ℕ) :
    deriv (term (j+1)) (-1) * ((j+1)*(2*j+1):ℂ) =
      deriv (term j) (-1) * (-1+j) + term j (-1) := by
  have h := ((derivable_term (j+1) (-1)).hasDerivAt.mul_const ((j+1)*(2*j+1):ℂ))
  have h' := (derivable_term j (-1)).hasDerivAt.mul ((hasDerivAt_id' (-1:ℂ)).add_const (j:ℂ))
  simp_rw [term_step] at h
  simpa using h.unique h'

private theorem deriv_term_norm (j : ℕ) :
    ‖deriv (term (j+2)) (-1)‖ ≤ (1/6:ℝ)*(1/2)^j := by
  induction j with
  | zero =>
    have h := deriv_step 1
    norm_num [term_one] at h
    have he : deriv (term 2) (-1) = ((-(1/6):ℝ):ℂ) := by
      push_cast
      linear_combination h / 6
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  | succ j ih =>
    have h := deriv_step (j+2)
    rw [term_zero,add_zero,show (-1:ℂ)+(↑(j+2:ℕ)) = ((j+1:ℝ):ℂ) by push_cast;ring,
      show ((↑(j+2:ℕ)+1)*(2*↑(j+2:ℕ)+1):ℂ) = (((j+3)*(2*j+5):ℝ):ℂ) by push_cast;ring] at h
    have hm := congrArg norm h
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hm
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j+3)*(2*j+5):ℝ))
    rw [hm,pow_succ,← mul_assoc (1/6:ℝ) ((1/2)^j),mul_assoc ((1/6:ℝ)*(1/2)^j)]
    exact mul_le_mul ih (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      (by positivity)

/-- The derivative at the limiting zero is positive. The first two
coefficients contribute one, and the remaining series has norm at most one third. -/
theorem critical_simple : 0 < (deriv (fun r => M r (1/2)) (-1)).re := by
  let d := deriv (fun r => M r (1/2)) (-1)
  have h₀ : deriv (term 0) (-1) = 0 := by
    rw [show term 0 = fun _ => 1 by ext; simp [term,coeff_zero]]
    simp
  have h₁ : deriv (term 1) (-1) = 1 := by
    rw [show term 1 = fun x => x by exact funext term_one]
    simp
  have hs : HasSum (fun j => deriv (term (j+2)) (-1)) (d-1) := by
    rw [hasSum_nat_add_iff (f := fun j => deriv (term j) (-1)) 2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h₀,h₁,sub_add_cancel]
    exact hasSum_deriv_s _ _
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/6)
  have hd := hs.norm_le_of_bounded hg deriv_term_norm
  have he := (Complex.abs_re_le_norm (d-1)).trans hd
  rw [Complex.sub_re,Complex.one_re] at he
  change 0 < d.re
  linarith [(abs_le.mp he).1]

end CLRT.Kummer
