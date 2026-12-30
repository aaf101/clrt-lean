module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix J.6. Taylor interpolation at small shifts. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology Matrix
open scoped ContDiff
namespace CLRT.Upper.SmallShift

/-- The degree-two coefficient of a polynomial of degree less than m
is bounded by its maximum on the unit interval times a constant depending
only on m. Use the inverse Vandermonde matrix at m equally spaced nodes. -/
theorem polynomial_bound (m : ℕ) (hm : 2 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ℕ → ℝ) (B : ℝ), 0 ≤ B →
    (∀ t ∈ Icc (0:ℝ) 1, |∑ i ∈ Finset.range m, t^i * c i| ≤ B) → |c 2| ≤ K*B := by
  let v : Fin m → ℝ := fun i => (i.val:ℝ) / m
  let V := vandermonde v
  let j : Fin m := ⟨2,hm⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hv : Function.Injective v := by
    intro i l h
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ hp.ne').mp h
  have hin : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨(∑ i, |V⁻¹ j i|) + 1,by positivity,?_⟩
  intro c B hB hb
  let w : Fin m → ℝ := fun i => c i.val
  have he (i : Fin m) : |(V.mulVec w) i| ≤ B := by
    have hi : v i ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hp.le,
        (div_le_one hp).mpr (by exact_mod_cast i.isLt.le)⟩
    have ht := hb (v i) hi
    rw [← Fin.sum_univ_eq_sum_range] at ht
    exact ht
  have heq : c 2 = ∑ i, V⁻¹ j i * (V.mulVec w) i := by
    change w j = (V⁻¹.mulVec (V.mulVec w)) j
    rw [mulVec_mulVec,nonsing_inv_mul V hin,one_mulVec]
  rw [heq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

/-- Taylor's expansion in the shift variable with a genuine intermediate
point. The zero increment is included for the leftmost grid point. -/
theorem taylor_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {m : ℕ} (hm : 0 < m) (x h : ℝ) :
    ∃ y ∈ uIcc x (x+h),
      f (x+h) - (∑ i ∈ Finset.range m, h^i * (iteratedDeriv i f x / (i.factorial:ℝ))) =
        iteratedDeriv m f y * h^m / (m.factorial:ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  by_cases hz : h = 0
  · refine ⟨x,left_mem_uIcc,?_⟩
    subst h
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have ht : x ≠ x+h := by simpa
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=j) ht
    ((hf.of_le (by simp)).contDiffOn)
  have hp : taylorWithinEval f j (uIcc x (x+h)) x (x+h) =
      ∑ i ∈ Finset.range (j+1), h^i * (iteratedDeriv i f x / (i.factorial:ℝ)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      (hf.of_le (by simp)).contDiffAt left_mem_uIcc,smul_eq_mul]
    ring
  rw [hp,add_sub_cancel_left] at he
  exact ⟨y,uIoo_subset_uIcc_self hy,he⟩

end CLRT.Upper.SmallShift

