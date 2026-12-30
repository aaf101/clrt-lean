module

public import CLRT.Sphere
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar probability on the real orthogonal group

Section `sec:rates` averages over all common orthogonal changes of
coordinates. The unitary continuous linear operators on the real
Euclidean space form a compact group. Normalizing Haar measure on the
whole group gives a probability invariant under both left and right
multiplication.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set TopologicalSpace WithLp

namespace CLRT.RotationAverage

variable {k : ℕ}

/-- Section `sec:rates`. Real orthogonal operators, including reflections. -/
abbrev Orthogonal (k : ℕ) := ↥(unitary (Vec k →L[ℝ] Vec k))

local instance : ContinuousStar (Vec k →L[ℝ] Vec k) := ⟨ContinuousLinearMap.adjoint.continuous⟩

def whole (k : ℕ) : PositiveCompacts (Orthogonal k) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

/-- Section `sec:rates`. Haar measure normalized on the whole group. -/
def uniform (k : ℕ) : Measure (Orthogonal k) := Measure.haarMeasure (whole k)

instance (k : ℕ) : IsProbabilityMeasure (uniform k) :=
  ⟨Measure.haarMeasure_self (K₀ := whole k)⟩

instance (k : ℕ) : (uniform k).IsHaarMeasure := by
  unfold uniform
  infer_instance

instance (k : ℕ) : (uniform k).IsMulRightInvariant := by
  constructor
  intro H
  have hm : Measurable (fun G : Orthogonal k => G * H) := measurable_id.mul_const _
  have hp : IsProbabilityMeasure ((uniform k).map (fun G => G * H)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh := Measure.isHaarMeasure_map_mul_right (uniform k) H
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Section `sec:rates`. Apply an orthogonal operator to one column. -/
def act (H : Orthogonal k) := rotate (Unitary.linearIsometryEquiv H)

theorem act_continuous : Continuous (fun p : Orthogonal k × (Fin k → ℝ) => act p.1 p.2) := by
  have hH : Continuous (fun p : Orthogonal k × (Fin k → ℝ) =>
      (p.1 : Vec k →L[ℝ] Vec k)) := continuous_subtypeVal.comp continuous_fst
  have hu := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (continuous_snd (X := Orthogonal k))
  exact (PiLp.continuous_ofLp 2 _).comp (hH.clm_apply hu)

theorem act_trans (G : Orthogonal k) (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S : Fin k → ℝ) :
    act (G * Unitary.linearIsometryEquiv.symm H) S = act G (rotate H S) := by
  unfold act
  rw [map_mul, MulEquiv.apply_symm_apply]
  rfl

/-- Section `sec:rates`. The two columns undergo the same rotation. -/
def joint (H : Orthogonal k) : Columns k → Columns k := Prod.map (act H) (act H)

theorem joint_measurable :
    Measurable (fun p : Columns k × Orthogonal k => joint p.2 p.1) :=
  (act_continuous.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (act_continuous.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem joint_preserves (H : Orthogonal k) (u : Fin k → ℝ) (a b : ℝ) :
    MeasurePreserving (joint H) (columnsLaw (a • u) (b • u))
      (columnsLaw (a • act H u) (b • act H u)) := by
  have hp (c : ℝ) : MeasurePreserving (act H) (Conditional.gaussian (c • u))
      (Conditional.gaussian (c • act H u)) :=
    ⟨rotate_measurable _,by unfold act; rw [rotate_shift,rotate_smul]⟩
  exact (hp a).prod (hp b)

end CLRT.RotationAverage
