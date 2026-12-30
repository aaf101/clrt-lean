module

public import CLRT.UpperStripDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Upper
open FirstOrder

variable {α : ℝ}

/-- `sec:logproof`. Added rejection is a measurable function. -/
theorem positive_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) :
    Measurable (positive n hα ψ) :=
  (ψ.measurable.sub (clrtLevel n hα).1.measurable).max measurable_const

/-- `sec:logproof`. The positive part of a change in rejection lies
between zero and one. -/
theorem positive_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) : positive n hα ψ p ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le ((sub_le_self _ ((clrtLevel n hα).1.bounds p).1).trans
    (ψ.bounds p).2) zero_le_one⟩

/-- `sec:logproof`. Additional rejection requires that the CLRT accept. -/
theorem positive_accept (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) (hp : 0 < positive n hα ψ p) :
    lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ knownCritical n α (colSq p.2) := by
  by_contra! h
  have he : (clrtLevel n hα).1.reject p = 1 :=
    (clrt_reject (knownCritical_measurable n hα) p.1 p.2).trans (ite_eq_left h)
  unfold positive at hp
  rw [he,max_eq_right (sub_nonpos.mpr (ψ.bounds p).2)] at hp
  exact lt_irrefl _ hp

/-- `sec:logproof`. The signed boundary gap is measurable. -/
theorem offset_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (offset n α) := by
  have hm := knownCritical_measurable n hα
  unfold offset Rates.boundary colSq colDot
  fun_prop

/-- `sec:logproof`. A positive change is supported on nonnegative gaps,
including the chosen version of the test at T=0. -/
theorem offset_nonneg (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) (hp : 0 < positive n hα ψ p) :
    0 ≤ offset n α p := by
  let q := colSq p.2
  let c := knownCritical n α q
  let y := (colDot p.1 p.2)^2/q
  have hc : 0 < c := cutoff_positive (n+1) hα q
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := (lr_le_iff _ _ _ _ hc).mp (positive_accept n hα ψ p hp)
  have hz : q*y = (colDot p.1 p.2)^2 := by
    rcases hq.eq_or_lt with he|he
    · have h₂ : p.2 = 0 := (colSq_eq_zero _).mp he.symm
      rw [← he,zero_mul,h₂]
      simp [colDot]
    · exact mul_div_cancel₀ _ he.ne'
  have hh := mul_le_mul_of_nonneg_left h hc.le
  rw [mul_add,mul_div_cancel₀ _ hc.ne'] at hh
  change 0 ≤ c*(1-(colSq p.1-y)/(q+c)) - y
  rw [sub_nonneg,mul_sub,mul_one,← mul_div_assoc,le_sub_comm,div_le_iff₀ (add_pos_of_nonneg_of_pos hq hc)]
  linarith only [hh,hz]

/-- `sec:logproof`. At each fixed second column the boundary gap
is a constant minus a quadratic form in the first column. -/
theorem offset_scale (n : ℕ) (α r : ℝ) (S T : Fin (n+2) → ℝ) :
    knownCritical n α (colSq T) - offset n α (r • S,T) =
      r^2 * (knownCritical n α (colSq T) - offset n α (S,T)) := by
  have hd : colDot (r • S) T = r * colDot S T := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [offset,Rates.boundary,colSq_smul,hd]
  ring

end CLRT.Upper
