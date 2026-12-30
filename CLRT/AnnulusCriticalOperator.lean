module

public import CLRT.AnnulusProfileRegular
public import CLRT.AnnulusProfileTaper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Critical differential operators and uniform derivative bounds in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

theorem RegularProfile.mulPow {j : ℕ} (h : RegularProfile (ν+j) U) :
    RegularProfile ν (fun t => t^j * U t) := by
  induction j generalizing U with
  | zero => simpa using h
  | succ j ih =>
    rw [← Nat.add_assoc] at h
    have hh := ih h.mulX
    simpa only [pow_succ, mul_assoc] using hh

theorem RegularProfile.divPow (h : RegularProfile ν U) (j : ℕ) :
    RegularProfile (ν+j) (fun t => U t / t^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [← Nat.add_assoc]
    simpa only [pow_succ,div_div] using ih.divX


/-- The homogeneous operators in `sec:rapid`, written without negative exponents.
At order l every summand is a constant times x^(j−2l) P^(j)(x). -/
def homogeneous (l N : ℕ) (a : ℕ → ℝ) (P : ℝ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range N, a j * (x^j * iteratedDeriv j P x / x^(2*l))

theorem homogeneous_regular (h : RegularProfile ν U) (l N : ℕ) (a : ℕ → ℝ) :
    RegularProfile (ν+2*l) (homogeneous l N a U) :=
  regular_profile_sum _ _ fun j _ =>
    (((h.iterated j).mulPow).divPow (2*l)).const_mul (a j)

theorem homogeneous_residual (h : RegularProfile ν U) {l : ℕ} (hl : 0 < l)
    (N : ℕ) (a : ℕ → ℝ) : RegularProfile (ν+2) (homogeneous l N a U) :=
  (homogeneous_regular h l N a).weaken (by omega)


theorem RegularProfile.uniform (h : RegularProfile ν U) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ≥ (0:ℝ), |iteratedDeriv j U x| * x^(ν+j) ≤ K := by
  obtain ⟨A,hA,ha⟩ := (h.control j).2
  have hc : Continuous (fun t => iteratedDeriv j U t * t^(ν+j)) :=
    (h.smooth.continuous_iteratedDeriv j (by simp)).mul (continuous_id.pow _)
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=0) (b:=3/2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A R,by positivity,fun t ht => ?_⟩
  rcases le_or_gt (3/2) t with hh|hh
  · exact (ha t hh).trans (le_max_left _ _)
  · have hn := hR t ⟨ht,hh.le⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg ht _)] at hn
    exact hn.trans (le_max_right _ _)


/-- The scaled, tapered profiles retain all derivative bounds uniformly as
the truncation radius varies in `sec:rapid`. -/
theorem RegularProfile.tapered_uniform (h : RegularProfile ν U) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ l > 0, ∀ x ≥ (0:ℝ),
    |iteratedDeriv j (fun t => taper l t * U t) x| * x^(ν+j) ≤ K := by
  choose A hA ha using taper_control
  choose D hD hd using h.uniform
  let c := fun i => (j.choose i : ℝ) * A i * D (j-i)
  have hc : 0 ≤ ∑ i ∈ Finset.range (j+1), c i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i).le) (hD _).le
  refine ⟨(∑ i ∈ Finset.range (j+1), c i) + 1,by positivity,fun l hl x hx => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [iteratedDeriv_fun_mul (((taper_smooth l).of_le (by simp)).contDiffAt)
    ((h.smooth.of_le (by simp)).contDiffAt)]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hx _)).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j.choose i:ℝ))]
  have h₁ := ha i l hl x hx
  have h₂ := hd (j-i) x hx
  change _ ≤ (j.choose i:ℝ) * A i * D (j-i)
  rw [show ν+j = i+(ν+(j-i)) by omega,pow_add]
  exact (le_of_eq (by ring : _ = (j.choose i:ℝ) * (|iteratedDeriv i (taper l) x| * x^i) *
    (|iteratedDeriv (j-i) U x| * x^(ν+(j-i))))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity)
        (mul_nonneg (by positivity) (hA i).le))

end CLRT.Annulus

