module

public import CLRT.PositiveBranch

/-!
# The cutoff parameterized by the second axis

In `eq:compare` and Appendix D.1 the argument is X=q+c(q). The function
below solves the acceptance equation for c when X is held fixed. On the
observed branch X≥c(0), subtracting c recovers the original q.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT
open Calibration

/-- Solve the swapped calibration equation for the first axis.
The default zero is unused when the axis is in the observed range. -/
def axisCut (n : ℕ) (α X : ℝ) : ℝ := by
  classical
  exact if h : ∃ c : ℝ, 0 < c ∧ M (residualCalibration n) X c = 1-α then
    h.choose else 0

/-- At every positive solution of the calibration equation the first axis
is exactly the cutoff recovered by inversion. -/
theorem axisCut_eq_of_mass (n : ℕ) {α c X : ℝ} (hc : 0 < c) (hX : 0 < X)
    (he : M (chiCalibration n) c X = 1-α) :
    axisCut n α X = c := by
  rw [M_swap n hc hX] at he
  have h : ∃ t : ℝ, 0 < t ∧ M (residualCalibration n) X t = 1-α := ⟨c,hc,he⟩
  unfold axisCut
  rw [dite_eq_left h]
  exact (strict_second _ hX).injOn h.choose_spec.1 hc (h.choose_spec.2.trans he.symm)

/-- Inverting a boundary point at any observed q recovers its CLRT cutoff. -/
theorem axisCut_on_curve (n : ℕ) {α q : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hq : 0 ≤ q) :
    axisCut n α (q + knownCritical n α q) = knownCritical n α q := by
  obtain ⟨hc,he⟩ := cutoff_spec (chiCalibration n) hα hq
  simp only [knownCritical,max_eq_left hq]
  exact axisCut_eq_of_mass n hc (add_pos_of_nonneg_of_pos hq hc) he

private theorem axis_range (n : ℕ) {α X : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hX : knownCritical n α 0 ≤ X) :
    ∃ q : ℝ, 0 ≤ q ∧ q + knownCritical n α q = X := by
  have hp := (critical_positive n hα 0).le.trans hX
  have hf : Continuous (fun q => q + knownCritical n α q) :=
    continuous_id.add (critical_continuous n hα)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hp hf.continuousOn
    (show X ∈ Icc _ _ from ⟨by simpa using hX,
      le_add_of_nonneg_right (critical_positive n hα X).le⟩)
  exact ⟨q,hq.1,he⟩

/-- The exact calibration and CLRT identities on the entire observed
range of the second axis, including the initial point X=c(0). -/
theorem axisCut_spec (n : ℕ) {α X : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hX : knownCritical n α 0 ≤ X) :
    0 < axisCut n α X ∧ M (chiCalibration n) (axisCut n α X) X = 1-α ∧
    0 ≤ X - axisCut n α X ∧
    axisCut n α X = knownCritical n α (X - axisCut n α X) := by
  obtain ⟨q,hq,rfl⟩ := axis_range n hα hX
  rw [axisCut_on_curve n hα hq, add_sub_cancel_right]
  refine ⟨critical_positive n hα q,?_,hq,rfl⟩
  simp only [knownCritical,max_eq_left hq]
  exact (cutoff_spec (chiCalibration n) hα hq).2

theorem axisCut_eventually (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ X in atTop, 0 < axisCut n α X ∧ M (chiCalibration n) (axisCut n α X) X = 1-α ∧
      0 ≤ X - axisCut n α X ∧
      axisCut n α X = knownCritical n α (X - axisCut n α X) :=
  (eventually_ge_atTop _).mono fun _ hX => axisCut_spec n hα hX

/-- Fixing X and letting it diverge also sends the recovered q to infinity. -/
theorem axisCut_q_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun X => X - axisCut n α X) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [axisCut_eventually n hα, eventually_ge_atTop
    (b + cutoff (chiCalibration n) α 0)] with X hX hb
  obtain ⟨_,_,hq,he⟩ := hX
  simp only [knownCritical,max_eq_left hq] at he
  have hc := (cutoff_strictAnti (chiCalibration n) hα).antitoneOn
    (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hq hq
  exact (le_sub_iff_add_le).mpr ((add_le_add_right (he.le.trans hc) b).trans hb)

/-- The inverse-axis cutoff and the q-indexed cutoff share c_* as their
limit at infinity. -/
theorem axisCut_limit (n : ℕ) {α c₀ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc₀ : 0 < c₀) (he : (chiSqLaw 1).real (Iic c₀) = 1-α) :
    Tendsto (axisCut n α) atTop (𝓝 c₀) := by
  refine ((cutoff_limit (chiCalibration n) hα hc₀ he).comp (axisCut_q_limit n hα)).congr' ?_
  filter_upwards [axisCut_eventually n hα] with X hX
  obtain ⟨_,_,hq,h⟩ := hX
  simp only [knownCritical,max_eq_left hq] at h
  exact h.symm

end CLRT
