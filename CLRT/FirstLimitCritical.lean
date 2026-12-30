module

public import CLRT.OracleProjection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT.FirstOrder

variable {α : ℝ}

/-- Critical value in `prop:firstorder`, including the constant cutoff
when k = 1. -/
def cutoff (hα : α ∈ Ioo (0:ℝ) 1) : ℕ → ℝ → ℝ
  | 0 => fun _ => zStar hα ^ 2
  | n+1 => knownCritical n α

theorem cutoff_positive (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    0 < cutoff hα n q := by
  cases n with
  | zero => exact sq_pos_of_pos (zStar_spec hα).1
  | succ n => exact (Calibration.cutoff_spec (chiCalibration n) hα (le_max_right q 0)).1

theorem cutoff_upper (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    cutoff hα n q ≤ cutoff hα n 0 := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [cutoff,knownCritical,knownCritical,max_self]
    exact (Calibration.cutoff_strictAnti (chiCalibration n) hα).antitoneOn
      le_rfl (le_max_right q 0) (le_max_right q 0)

theorem level_reject (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (S T : Fin (n+1) → ℝ) :
    (asTest (levelRule hα n) (n+1)).reject (S,T) =
      if cutoff hα n (colSq T) < lrStatistic (colSq S) (colSq T) (colDot S T)
      then 1 else 0 := by
  cases n with
  | zero => exact clrt_reject (c := fun _ => zStar hα ^ 2) measurable_const S T
  | succ n => exact clrt_reject (knownCritical_measurable n hα) S T


/-- The scalar critical value in `prop:firstorder` agrees with the
χ²(1) calibration of the limiting cutoff. -/
theorem zStar_cdf (hα : α ∈ Ioo (0:ℝ) 1) :
    (chiSqLaw 1).real (Iic (zStar hα ^ 2)) = 1-α := by
  let E := (Iic (zStar hα ^ 2))ᶜ
  let p : ℝ × ℝ → ℝ := fun v => v.1^2
  have he : MeasurableSet E := measurableSet_Iic.compl
  have hp : MeasurePreserving p (Scalar.law 0 0) (chiSqLaw 1) := by
    have hs : MeasurePreserving (fun s : ℝ => s^2) (gaussianReal 0 1) (chiSqLaw 1) :=
      ⟨measurable_id.pow_const _, chiSqLaw_one.symm⟩
    exact hs.comp measurePreserving_fst
  have hh : Scalar.cutoff (zStar hα) = (p ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ) := by
    funext v
    have hz : p v ∈ E ↔ zStar hα < |v.1| := by
      rw [mem_compl_iff,mem_Iic,not_le]
      change zStar hα ^ 2 < v.1 ^ 2 ↔ _
      rw [← sq_abs v.1,sq_lt_sq₀ (zStar_spec hα).1.le (abs_nonneg _)]
    simp only [Scalar.cutoff,Set.indicator,mem_preimage,hz,Pi.one_apply]
  have h := (zStar_spec hα).2 0
  rw [Scalar.power,hh,integral_indicator_one (hp.measurable he),
    hp.measureReal_preimage he.nullMeasurableSet] at h
  unfold E at h
  rw [probReal_compl_eq_one_sub measurableSet_Iic] at h
  linarith

theorem cutoff_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (cutoff hα n) atTop (𝓝 (zStar hα ^ 2)) := by
  cases n with
  | zero => exact tendsto_const_nhds
  | succ n =>
    have ht : Tendsto (fun q : ℝ => max q 0) atTop atTop :=
      tendsto_atTop_mono (fun q => le_max_left q 0) tendsto_id
    exact (Calibration.cutoff_limit (chiCalibration n) hα
      (sq_pos_of_pos (zStar_spec hα).1) (zStar_cdf hα)).comp ht

end CLRT.FirstOrder
