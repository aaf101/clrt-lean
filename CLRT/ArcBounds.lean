module

public import CLRT.ArcIntegral

/-! Universal disagreement bounds for all binary competitors in `cor:setsrate`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal
namespace CLRT.Arc
open Inversion Rates FirstOrder
variable {k n l : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {φ ψ : Test (Columns k)} {u : Fin k → ℝ} {v : ℝ × ℝ} {p : ℝ → ℝ × ℝ}

variable {τ : Test (Columns (n+2))} {w : Fin (n+2) → ℝ}

theorem prob_changed_le (hb : τ.Binary) (hf : feasible C n hα τ)
    (R : ℝ) (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1)
    {t : ℝ} (ht : (p t).1^2+(p t).2^2 = 1) :
    (Inversion.signalLaw R w v).real (symmDiff (accepted (invert τ p) t)
      (accepted (invert (clrtLevel n hα).1 p) t)) ≤ D C n hα R := by
  rw [prob_changed (self C n hα).binary hb R w v ht]
  exact le_D hf (signal_square R hv ht) hw

theorem changed_bound (hb : τ.Binary) (hf : feasible C n hα τ)
    (R : ℝ) (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1) :
    changed (clrtLevel n hα).1 τ R w v ≤ π*D C n hα R :=
  (interval_arc_bounds ∅ (by simp)
    (measurable_invert _ circular_continuous) (measurable_invert τ circular_continuous)
    (fun t => prob_changed_le hb hf R hw hv (p := circular) (circular_unit t))).2

open Raw in
/-- Inversion after observation of the full data matrix. The statistic
is fixed once for all candidates. -/
def rawSet (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ) (τ : Test (Columns k)) :=
  (fun z : Columns (k+l) × ℝ => (standardized C Z z.1,z.2)) ⁻¹'
    invert τ (coefficient C)

theorem rawSet_data (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ) (τ : Test Data) :
    rawSet C Z (asTest τ k) = rawConfidence C Z τ := rfl

theorem measurable_rawSet (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec) (τ : Test (Columns k)) : MeasurableSet (rawSet C Z τ) :=
  (((standardized_law C Z hz 0 0).measurable.comp measurable_fst).prodMk measurable_snd)
    (measurable_invert τ (coefficient_continuous C))

open Raw in
/-- `cor:setsrate`. The interval bound holds for the original observations,
on every finite-measure candidate set. -/
theorem raw_bound (hb : τ.Binary) (hf : feasible C n hα τ)
    (Z : Matrix (Fin (n+2+l)) (Fin (n+2)) ℝ) (hz : Function.Injective Z.mulVec)
    (β : ℝ) (a : Fin (n+2) → ℝ) (I : Set ℝ) (hI : volume I < ∞) :
    length (rawLaw C Z (β,a)) (volume.restrict I)
      (symmDiff (rawSet C Z τ) (rawConfidence C Z (knownRule n hα))) ≤
      volume.real I * D C n hα (strength (designEquiv Z hz a) * axisNorm C β) := by
  refine (interval_arc_bounds I hI (measurable_rawConfidence C Z hz _)
    (measurable_rawSet C Z hz τ) ?_).1
  intro t
  let E := symmDiff (accepted (invert τ (coefficient C)) t)
    (accepted (invert (clrtLevel n hα).1 (coefficient C)) t)
  have hm : MeasurableSet E := (measurable_prodMk_right
    (measurable_invert τ (coefficient_continuous C))).symmDiff
    (measurable_prodMk_right (measurable_invert _ (coefficient_continuous C)))
  change (rawLaw C Z (β,a)).real (standardized C Z ⁻¹' E) ≤ _
  rw [(standardized_law C Z hz β a).measureReal_preimage hm.nullMeasurableSet]
  obtain ⟨u,hu,he⟩ := structural_signal 0 C β (designEquiv Z hz a)
  rw [he]
  exact prob_changed_le hb hf _ hu (coefficient_unit C β) (p := coefficient C) (coefficient_unit C t)

end CLRT.Arc
