module

public import CLRT.ABCDataPhase
public import CLRT.ABCGaussian
public import CLRT.ABCBoundary
public import CLRT.UpperStripBasic
public import CLRT.BoundaryBoxes
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the decision rule to the signed integral and boundary loss in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.FirstOrder
namespace CLRT.ABC

variable {α v l : ℝ} {k : ℕ}

theorem yStat_continuousOn :
    ContinuousOn (yStat (k := k)) {p | 0 < colSq p.2} := by
  unfold yStat
  exact ContinuousOn.div (by unfold colDot; fun_prop) (by unfold colSq; fun_prop)
    (fun _ hp => ne_of_gt hp)

theorem dStat_continuousOn :
    ContinuousOn (dStat (k := k)) {p | 0 < colSq p.2} :=
  ContinuousOn.sub (by unfold colSq; fun_prop) yStat_continuousOn

/-- Measurability includes the chosen version at zero second column. -/
theorem data_Y_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Measurable (fun p : Columns (n+2) =>
      Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)) := by
  have hm := knownCritical_measurable n hα
  have hd := dStat_measurable (k := n+2)
  unfold Y colSq
  fun_prop

theorem data_Y_continuousOn (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun p : Columns (n+2) =>
      Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)) {p | 0 < colSq p.2} := by
  have hq : Continuous (fun p : Columns (n+2) => colSq p.2) := by unfold colSq; fun_prop
  have hc := (critical_continuous n hα).comp hq
  exact continuousOn_const.sup (hc.continuousOn.mul (continuousOn_const.sub
    (dStat_continuousOn.div (hq.add hc).continuousOn
      (fun p hp => ne_of_gt (add_pos hp (critical_positive n hα _))))))

/-- The replacement coordinate is bounded uniformly in the data. -/
theorem data_Y_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (p : Columns (n+2)) :
    Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p) ∈ Icc 0 (knownCritical n α 0) := by
  have hq : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have hc := critical_positive n hα (colSq p.2)
  have hp := div_nonneg (dStat_nonneg p) (add_nonneg hq hc.le)
  exact ⟨le_max_left _ _, max_le (critical_positive n hα 0).le
    ((mul_le_of_le_one_right hc.le (sub_le_self _ hp)).trans (cutoff_upper (n+1) hα _))⟩

theorem data_offset (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (p : Columns (n+2)) :
    0 ≤ Upper.offset n α p ↔
      lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ knownCritical n α (colSq p.2) := by
  let q := colSq p.2
  let c := knownCritical n α q
  have hq : 0 ≤ q := by unfold q colSq; positivity
  have hc : 0 < c := critical_positive n hα _
  have he : q * yStat p = colDot p.1 p.2 ^ 2 := by
    rcases hq.eq_or_lt with h|h
    · have ht := (colSq_eq_zero p.2).mp h.symm
      rw [← h,zero_mul,ht]
      simp [colDot]
    · exact mul_div_cancel₀ _ h.ne'
  change 0 ≤ c*(1-(colSq p.1-yStat p)/(q+c))-yStat p ↔ _ ≤ c
  rw [sub_nonneg,mul_sub,mul_one,← mul_div_assoc,le_sub_comm,
    div_le_iff₀ (add_pos_of_nonneg_of_pos hq hc),lr_le_iff_det _ _ _ _ hc,← he]
  unfold q
  constructor <;> intro h <;> linarith only [h]

/-- The CLRT accepts exactly when the untruncated gap is nonnegative. -/
theorem data_decision (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (p : Columns (n+2)) :
    (clrtLevel n hα).1.reject p = if 0 ≤ Upper.offset n α p then 0 else 1 := by
  refine (clrt_reject (knownCritical_measurable n hα) p.1 p.2).trans ?_
  simp only [data_offset n hα p, ← not_lt,ite_not]

private theorem data_Y_gap (n : ℕ) (α : ℝ) (p : Columns (n+2)) :
    Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p) - yStat p =
      max (-(yStat p)) (Upper.offset n α p) := by
  rw [Y,← max_sub_sub_right,zero_sub]
  rfl

/-- The sign relation in `eq:ABC` holds pointwise, also when q=0 or
the untruncated cutoff is negative. -/
theorem data_sign (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) :
    (ψ.reject p - (clrtLevel n hα).1.reject p) *
      (yStat p - Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)) ≤ 0 := by
  rw [data_decision n hα, ← neg_sub _ (yStat p), data_Y_gap]
  split
  · rename_i h
    rw [sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (ψ.bounds p).1
      (neg_nonpos.mpr (h.trans (le_max_right _ _)))
  · rename_i h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ψ.bounds p).2)
      (neg_nonneg.mpr (max_le (neg_nonpos.mpr (yStat_nonneg p)) (not_le.mp h).le))

/-- Added rejection occurs only where truncation of the cutoff does
not change the boundary gap. -/
theorem data_loss (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) :
    Upper.positive n hα ψ p * |Upper.offset n α p| ≤
      |ψ.reject p - (clrtLevel n hα).1.reject p| *
        |yStat p - Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)| := by
  rw [Upper.positive, data_decision n hα, abs_sub_comm (yStat p), data_Y_gap]
  split
  · rename_i h
    rw [sub_zero,max_eq_left (ψ.bounds p).1,abs_of_nonneg (ψ.bounds p).1,
      max_eq_right ((neg_nonpos.mpr (yStat_nonneg p)).trans h)]
  · rw [max_eq_right (sub_nonpos.mpr (ψ.bounds p).2),zero_mul]
    positivity

/-- `eq:ABC`. The observed kernel difference equals the absolute
change in rejection times the slope integrated across the boundary gap. -/
theorem data_gain (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) (z : ℂ) (hv : v ∈ Icc (0:ℝ) 1) :
    (↑(ψ.reject p - (clrtLevel n hα).1.reject p):ℂ) *
      (J z (colSq p.2) (Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)) (dStat p) v -
        J z (colSq p.2) (yStat p) (dStat p) v) =
    (↑|ψ.reject p - (clrtLevel n hα).1.reject p|:ℂ) *
      ∫ u in min (yStat p) (Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p))..
        max (yStat p) (Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)),
        slope z (colSq p.2) u (dStat p) v :=
  signed_gain z (by unfold colSq; positivity) (le_max_left _ _) (yStat_nonneg p)
    (dStat p) hv (data_sign n hα ψ p)

/-- The integrand of the conditional loss is nonnegative for real
nonnegative scales, including on the truncated part of the boundary. -/
theorem data_gain_nonneg (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) (hl : 0 ≤ l) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ ((↑(ψ.reject p - (clrtLevel n hα).1.reject p):ℂ) *
      (J l (colSq p.2) (Y (knownCritical n α (colSq p.2)) (colSq p.2) (dStat p)) (dStat p) v -
        J l (colSq p.2) (yStat p) (dStat p) v)).re :=
  signed_gain_nonneg hl (by unfold colSq; positivity) (le_max_left _ _) (yStat_nonneg p)
    (dStat p) hv (data_sign n hα ψ p)

end CLRT.ABC
