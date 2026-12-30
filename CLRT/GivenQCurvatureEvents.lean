module

public import CLRT.Shift
import all CLRT.Conditional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Event comparisons and weights when conditioning on the squared norm in `prop:conditional`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.GivenQ
open Real Conditional ProbabilityTheory

variable {k n m : ℕ} {u : Fin k → ℝ}



theorem weight_int (ψ : Test (Columns k)) (μ : Measure (Columns k)) [IsFiniteMeasure μ]
    (w : ℝ → ℝ) (hw : Measurable w) (hp : ∀ q, 0 ≤ w q) (hb : ∃ B, ∀ q, w q ≤ B) :
    Integrable (fun p => ψ.reject p * w (colSq p.2)) μ := by
  obtain ⟨B,hB⟩ := hb
  apply ψ.mul_integrable
  have hm : Measurable (fun p : Columns k => w (colSq p.2)) :=
    hw.comp (by unfold colSq;fun_prop)
  exact Integrable.of_bound hm.aestronglyMeasurable B
    (ae_of_all _ fun p => (Real.norm_of_nonneg (hp _)).trans_le (hB _))


private theorem valid (ψ : Test (Columns k)) : Valid ψ.reject := ⟨ψ.measurable,ψ.bounds⟩


private theorem rejected_event (ψ : Test (Columns k)) (μ : Measure (Columns k))
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((rejected μ ψ.reject).map (fun p => colSq p.2)).real E =
      ∫ p in {p : Columns k | colSq p.2 ∈ E}, ψ.reject p ∂μ := by
  have hm : Measurable (fun p : Columns k => colSq p.2) := by unfold colSq;fun_prop
  rw [Measure.real_def,Measure.map_apply hm hE]
  change (rejected μ ψ.reject).real {p : Columns k | colSq p.2 ∈ E} = _
  have hs : MeasurableSet {p : Columns k | colSq p.2 ∈ E} := hm hE
  rw [←integral_indicator_one hs,rejected_integral μ (valid ψ),
    ←integral_indicator hs]
  simp only [Set.indicator,Pi.one_apply,mul_ite,mul_zero,mul_one]


theorem of_events (ψ φ : Test (Columns k)) (μ : Measure (Columns k)) [IsFiniteMeasure μ]
    (w : ℝ → ℝ) (hw : Measurable w) (hp : ∀ q, 0 ≤ w q) (hb : ∃ B, ∀ q, w q ≤ B)
    (h : ∀ E : Set ℝ, MeasurableSet E →
      0 ≤ ∫ p in {p : Columns k | colSq p.2 ∈ E}, ψ.reject p - φ.reject p ∂μ) :
    0 ≤ ∫ p, (ψ.reject p - φ.reject p) * w (colSq p.2) ∂μ := by
  let f (p : Columns k) := colSq p.2
  have hm : Measurable f := by unfold f colSq;fun_prop
  have hf (τ : Test (Columns k)) : IsFiniteMeasure (rejected μ τ.reject) :=
    isFiniteMeasure_of_le μ (rejected_le μ (valid τ))
  have h₁ := hf ψ
  have h₂ := hf φ
  have hle : (rejected μ φ.reject).map f ≤ (rejected μ ψ.reject).map f := by
    apply Measure.le_iff.mpr
    intro E hE
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [←Measure.real_def,←Measure.real_def]
    unfold f
    rw [rejected_event φ μ E hE,rejected_event ψ μ E hE]
    have hh := h E hE
    rw [integral_sub (ψ.integrable _) (φ.integrable _),sub_nonneg] at hh
    exact hh
  simp_rw [sub_mul]
  rw [integral_sub (weight_int ψ μ w hw hp hb) (weight_int φ μ w hw hp hb),sub_nonneg]
  obtain ⟨B,hB⟩ := hb
  have hi : Integrable w ((rejected μ ψ.reject).map f) :=
    Integrable.of_bound hw.aestronglyMeasurable B
      (ae_of_all _ fun _ => (Real.norm_of_nonneg (hp _)).trans_le (hB _))
  have he := integral_mono_measure hle (ae_of_all _ hp) hi
  rw [integral_map_of_stronglyMeasurable hm hw.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hm hw.stronglyMeasurable,
    rejected_integral μ (valid φ),rejected_integral μ (valid ψ)] at he
  exact he

end CLRT.GivenQ

