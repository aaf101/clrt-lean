module

public import CLRT.AnnulusHullBump
public import CLRT.AnnulusExpandSmooth
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed finite family for the local Taylor expansion in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open scoped ContDiff
namespace Expansion
open Finset (range)

private def cut (r : ℝ) := Real.smoothTransition (2*r-1) * Real.smoothTransition (3-r)

private theorem cut_smooth : ContDiff ℝ ∞ cut :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem cut_supported (j : ℕ) : Supported (fun r => cut r * r^j) := by
  refine ⟨cut_smooth.mul (contDiff_id.pow j),?_⟩
  intro x hx
  by_contra hn
  have ht : x < 1/2 ∨ 3 < x := by simp only [mem_Icc] at hn; grind
  rcases ht with hl|hu
  · exact hx (by simp [cut,Real.smoothTransition.zero_of_nonpos
      (by linarith : 2*x-1 ≤ 0)])
  exact hx (by simp [cut,Real.smoothTransition.zero_of_nonpos
    (by linarith : 3-x ≤ 0)])

private theorem cut_eq {f : ℝ → ℝ} (hf : RegularBump f) (r : ℝ) :
    cut r * f r = f r := by
  by_cases hz : f r = 0
  · simp [hz]
  have hr := hf.support hz
  simp [cut,Real.smoothTransition.one_of_one_le (by linarith [hr.1] : 1 ≤ 2*r-1),
    Real.smoothTransition.one_of_one_le (by linarith [hr.2] : 1 ≤ 3-r)]

private theorem cut_norm (r : ℝ) : |cut r| ≤ 1 := by
  have h := Real.smoothTransition.nonneg (2*r-1)
  have h' := Real.smoothTransition.nonneg (3-r)
  rw [cut,abs_of_nonneg (mul_nonneg h h')]
  exact (mul_le_of_le_one_left h' (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)


private theorem jet_remainder (m : ℕ) {f : ℝ → ℝ} (hf : RegularBump f) (x : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ,
      |f r - ∑ i ∈ range (m+1), (r-x)^i * (iteratedDeriv i f x / (i.factorial:ℝ))| ≤
      K * |r-x|^(m+1) := by
  have ht := hf.iterated (m+1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ht.smooth.continuous.continuousOn
  have hb (y : ℝ) : |iteratedDeriv (m+1) f y| ≤ |C|+1 := by
    by_cases hy : iteratedDeriv (m+1) f y = 0
    · rw [hy,abs_zero]; positivity
    exact (hC y (ht.support hy)).trans ((le_abs_self _).trans (by simp))
  refine ⟨(|C|+1)/(m+1).factorial,by positivity,fun r => ?_⟩
  rcases eq_or_ne x r with rfl|hn
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    simp
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=m) hn
    (hf.smooth.of_le (by simp)).contDiffOn
  have hco : taylorWithinEval f m (uIcc x r) x r =
      ∑ i ∈ range (m+1), (r-x)^i * (iteratedDeriv i f x / (i.factorial:ℝ)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
      (hf.smooth.contDiffAt.of_le (by simp)) left_mem_uIcc,smul_eq_mul]
    ring
  rw [← hco,he,abs_div,abs_mul,abs_pow,Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb y) (by positivity))
    (by positivity)).trans_eq (by ring)


private def basisCost (i j : ℕ) (x : ℝ) := (-x)^(i-j) * i.choose j / (i.factorial:ℝ)

private theorem basis_sum {i m : ℕ} (hi : i ≤ m) (x r t : ℝ) :
    (r-x)^i * (t / i.factorial) =
      ∑ j ∈ range (m+1), basisCost i j x * t * r^j := by
  rw [sub_eq_add_neg,add_pow,Finset.sum_mul]
  have h := Finset.sum_subset (f:=fun j => basisCost i j x * t * r^j)
    (Finset.range_mono (Nat.succ_le_succ hi)) (by
      intro j _ hj
      have hlt : i < j := by rw [Finset.mem_range] at hj; omega
      simp [basisCost,Nat.choose_eq_zero_of_lt hlt])
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold basisCost
  ring

private theorem basis_repr (m : ℕ) (x r : ℝ) (t : ℕ → ℝ) :
    cut r * (∑ i ∈ range (m+1), (r-x)^i * (t i / i.factorial)) =
      ∑ j ∈ range (m+1), (∑ i ∈ range (m+1), basisCost i j x * t i) * (cut r * r^j) := by
  rw [Finset.sum_congr rfl (fun i hi => basis_sum
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) x r (t i)),Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `sec:rapid`, F.2. A single finite family of compactly supported
weights spans all Taylor jets of the requested order on the annulus. -/
theorem jet_basis (m : ℕ) :
    ∃ N : ℕ, ∃ φ : ℕ → ℝ → ℝ, ∃ p : ℕ → ℕ → ℝ → ℝ,
      (∀ j, Supported (φ j)) ∧ (∀ i j, ContDiff ℝ ∞ (p i j)) ∧
      ∀ f, RegularBump f → ∀ x ∈ Icc (1:ℝ) 2, ∃ K : ℝ, 0 < K ∧
      ∀ r : ℝ, |f r - ∑ j ∈ range N, (∑ i ∈ range (m+1),
        p i j x * iteratedDeriv i f x) * φ j r| ≤ K * |r-x|^(m+1) := by
  refine ⟨m+1,fun j r => cut r * r^j,basisCost,cut_supported,?_,?_⟩
  · intro i j
    unfold basisCost
    fun_prop
  intro f hf x _
  obtain ⟨K,hK,ht⟩ := jet_remainder m hf x
  refine ⟨K,hK,fun r => ?_⟩
  rw [← basis_repr m x r (fun i => iteratedDeriv i f x),← cut_eq hf r,
    ← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_norm r)).trans (ht r)

end Expansion
end CLRT.Annulus
