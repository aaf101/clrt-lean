module

public import CLRT.AnnulusHullBumpDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regularity and support of weight corrections in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CLRT.Annulus
variable {f g : ℝ → ℝ}

private def Ratio (f : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ x ∈ Ioo (1:ℝ) 2,
    |f x| * ((x-1)*(2-x))^j ≤ K * bump x

private theorem ratio_zero : Ratio (fun _ => 0) := by
  exact ⟨1,one_pos,0,fun x _ => by simpa using bump_nonneg x⟩

private theorem ratio_add (hf : Ratio f) (hg : Ratio g) : Ratio (fun x => f x + g x) := by
  obtain ⟨K,hK,j,hj⟩ := hf
  obtain ⟨L,hL,k,hk⟩ := hg
  refine ⟨K+L,add_pos hK hL,j+k,?_⟩
  intro x hx
  have hp := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hu : (x-1)*(2-x) ≤ 1 := by nlinarith [sq_nonneg (x-3/2)]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le _)).trans
  rw [add_mul,add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (hj x hx))
    ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans (hk x hx))
  · exact pow_le_pow_of_le_one hp.le hu (Nat.le_add_right _ _)
  exact pow_le_pow_of_le_one hp.le hu (Nat.le_add_left _ _)

private theorem ratio_sum {α : Type*} {f : α → ℝ → ℝ} (S : Finset α)
    (h : ∀ i ∈ S, Ratio (f i)) : Ratio (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ratio_zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact ratio_add (h a (Finset.mem_insert_self a S))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))


private theorem ratio_mul (hf : Ratio f) (hg : ContinuousOn g (Icc (1:ℝ) 2)) :
    Ratio (fun x => g x * f x) := by
  obtain ⟨K,hK,j,hj⟩ := hf
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨(|C|+1)*K,by positivity,j,?_⟩
  intro x hx
  have hp := bump_nonneg x
  have h₁ : |g x| ≤ |C|+1 := by
    rw [← Real.norm_eq_abs]
    exact (hC x (Ioo_subset_Icc_self hx)).trans ((le_abs_self C).trans (by simp))
  rw [abs_mul,mul_assoc,mul_assoc]
  exact mul_le_mul h₁ (hj x hx) (by
    have := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    positivity) (by positivity)

private theorem smooth_support_zero (hf : RegularBump f) {x : ℝ} (hx : x ∉ Icc (1:ℝ) 2) :
    f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact Function.notMem_support.mp (fun h => hy (hf.support h))

theorem RegularBump.derivative (hf : RegularBump f) : RegularBump (deriv f) := by
  refine ⟨contDiffOn_univ.mp
    (hf.smooth.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)),?_,?_⟩
  · intro x hx
    by_contra hn
    exact hx (by rw [(smooth_support_zero hf hn).deriv_eq,deriv_const])
  intro n
  simpa only [iteratedDeriv_succ'] using hf.ratio (n+1)

theorem RegularBump.iterated (hf : RegularBump f) (n : ℕ) :
    RegularBump (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivative


private theorem ratio_congr (hf : Ratio f) (he : EqOn g f (Ioo (1:ℝ) 2)) : Ratio g := by
  obtain ⟨K,hK,j,hj⟩ := hf
  exact ⟨K,hK,j,fun x hx => by rw [he hx]; exact hj x hx⟩

theorem regular_zero : RegularBump (fun _ => 0) := by
  refine ⟨contDiff_const,by simp,fun n => ?_⟩
  exact ratio_congr ratio_zero (fun x _ => by simp)

theorem RegularBump.add (hf : RegularBump f) (hg : RegularBump g) :
    RegularBump (fun x => f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth,?_,fun n => ?_⟩
  · intro x hx
    by_contra hn
    exact hx (by dsimp; rw [(smooth_support_zero hf hn).eq_of_nhds,
      (smooth_support_zero hg hn).eq_of_nhds,add_zero])
  exact ratio_congr (ratio_add (show Ratio (iteratedDeriv n f) from hf.ratio n)
    (show Ratio (iteratedDeriv n g) from hg.ratio n)) (fun x _ =>
      iteratedDeriv_add (hf.smooth.contDiffAt.of_le (by simp))
        (hg.smooth.contDiffAt.of_le (by simp)))

theorem regular_sum {α : Type*} {f : α → ℝ → ℝ} (S : Finset α)
    (h : ∀ i ∈ S, RegularBump (f i)) : RegularBump (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using regular_zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))


private theorem inside (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : x ∈ Ioo (1/2:ℝ) 3 :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem smooth_iterated (hg : ContDiffOn ℝ ∞ g (Ioo (1/2:ℝ) 3)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n g) (Ioo (1/2:ℝ) 3) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioo (by simp)

/-- `sec:rapid`, F.2. Multiplication by a smooth coefficient only needs
smoothness near the support. -/
theorem RegularBump.mul (hf : RegularBump f) (hg : ContDiffOn ℝ ∞ g (Ioo (1/2:ℝ) 3)) :
    RegularBump (fun x => g x * f x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_,fun n => ?_⟩
  · intro x
    by_cases hx : x ∈ Icc (1:ℝ) 2
    · exact (hg.contDiffAt (isOpen_Ioo.mem_nhds (inside x hx))).mul hf.smooth.contDiffAt
    apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [smooth_support_zero hf hx] with y hy
    exact mul_eq_zero_of_right _ hy
  · intro x hx
    exact hf.support fun h => hx (mul_eq_zero_of_right _ h)
  let A (i : ℕ) (x : ℝ) := (n.choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (n-i) f x
  have hA (i : ℕ) (_ : i ∈ Finset.range (n+1)) : Ratio (A i) := by
    have ht := (smooth_iterated hg i).continuousOn.mono (show Icc (1:ℝ) 2 ⊆ Ioo (1/2:ℝ) 3
      from fun _ hx => inside _ hx)
    exact ratio_mul (show Ratio (iteratedDeriv (n-i) f) from hf.ratio (n-i))
      (continuousOn_const.mul ht)
  apply ratio_congr (ratio_sum _ hA)
  intro x hx
  exact iteratedDeriv_mul ((hg.contDiffAt
    (isOpen_Ioo.mem_nhds (inside _ (Ioo_subset_Icc_self hx)))).of_le (by simp))
      (hf.smooth.contDiffAt.of_le (by simp))

theorem RegularBump.const_mul (hf : RegularBump f) (c : ℝ) :
    RegularBump (fun x => c * f x) :=
  hf.mul (g:=fun _ => c) contDiffOn_const

end CLRT.Annulus
