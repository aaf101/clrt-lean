module

public import CLRT.InversionDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gaussian law at each candidate line

Apply the rotation of the columns to the observations and their mean
simultaneously, then relate rejection probabilities to the calibrated rule.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Inversion

variable {k : ℕ}

/-- `sec:setproof`. A fixed sampling law before rotation to any candidate. -/
def signalLaw (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) : Measure (Columns k) :=
  columnsLaw ((R*v.1) • u) ((R*v.2) • u)

instance (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) : IsProbabilityMeasure (signalLaw R u v) := by
  unfold signalLaw
  infer_instance

/-- `sec:setproof`. Coefficients of u in the two rotated column means. -/
def transverse (R : ℝ) (v w : ℝ × ℝ) := R * (v.2*w.1 - v.1*w.2)
def axial (R : ℝ) (v w : ℝ × ℝ) := R * (v.1*w.1 + v.2*w.2)

private theorem shift (m n : Fin k → ℝ) :
    MeasurePreserving (fun D : Columns k => (m+D.1,n+D.2))
      (columnsLaw 0 0) (columnsLaw m n) := by
  have h (p : Fin k → ℝ) : MeasurePreserving (fun x => p+x)
      (Conditional.gaussian 0) (Conditional.gaussian p) :=
    ⟨measurable_const.add measurable_id, shifted_gaussian p⟩
  exact (h m).prod (h n)

variable {v w : ℝ × ℝ} {u : Fin k → ℝ} {R α ξ δ : ℝ} {φ ψ : Test Data}

/-- `eq:experiment` applied to an arbitrary candidate direction in `cor:inversion`. -/
theorem oriented_law (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ) (hw : w.1^2+w.2^2 = 1) :
    MeasurePreserving (oriented w) (signalLaw R u v)
      (columnsLaw ((transverse R v w) • u) ((axial R v w) • u)) := by
  let m := (R*v.1) • u
  let n := (R*v.2) • u
  let s := (transverse R v w) • u
  let t := (axial R v w) • u
  have he : oriented w ∘ (fun D : Columns k => (m+D.1,n+D.2)) =
      (fun D : Columns k => (s+D.1,t+D.2)) ∘ oriented w := by
    funext D
    apply Prod.ext <;> funext j <;>
      simp only [Function.comp_apply,oriented,mixColumns,fitColumn,m,n,s,t,transverse,axial,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have hrot : MeasurePreserving (oriented w) (columnsLaw (k := k) 0 0) (columnsLaw 0 0) :=
    mixColumns_centered k
    (show (-w.2)^2+w.1^2=1 by rw [neg_sq,add_comm,hw])
  refine ⟨hrot.measurable,?_⟩
  change (columnsLaw m n).map (oriented w) = columnsLaw s t
  rw [← (shift m n).map_eq,Measure.map_map hrot.measurable (shift m n).measurable,he]
  exact ((shift s t).comp hrot).map_eq

/-- `sec:setproof`. The signal length is independent of the candidate. -/
theorem signal_square (R : ℝ) (hv : v.1^2 + v.2^2 = 1) (hw : w.1^2 + w.2^2 = 1) :
    transverse R v w ^ 2 + axial R v w ^ 2 = R^2 := by
  unfold transverse axial
  calc
    _ = R^2 * (v.1^2 + v.2^2) * (w.1^2 + w.2^2) := by ring
    _ = R^2 := by rw [hv,hw,mul_one,mul_one]

variable {p : ℝ → ℝ × ℝ}

/-- `cor:inversion`. The probability of excluding a candidate equals
power at the corresponding transverse and axial means. -/
theorem exclusion (hb : φ.Binary) (R : ℝ) (u : Fin k → ℝ) (v : ℝ × ℝ)
    {t : ℝ} (ht : (p t).1^2 + (p t).2^2 = 1) :
    (signalLaw R u v).real (accepted (confidence φ p) t)ᶜ =
      meanPower φ (transverse R v (p t)) (axial R v (p t)) u := by
  let E := {D : Columns k | (asTest φ k).reject D ≠ 0}
  have he : MeasurableSet E :=
    (measurableSet_eq_fun (asTest φ k).measurable measurable_const).compl
  have hi : E.indicator (1 : Columns k → ℝ) = (asTest φ k).reject := by
    ext D
    rcases hb (statistic D) with h|h
    · have hz : (asTest φ k).reject D = 0 := h
      exact (indicator_of_notMem (fun hD : D ∈ E => hD hz) _).trans hz.symm
    · have ho : (asTest φ k).reject D = 1 := h
      exact (indicator_of_mem (show D ∈ E from ho.trans_ne one_ne_zero) _).trans ho.symm
  have h := oriented_law R u v ht
  change (signalLaw R u v).real (oriented (p t) ⁻¹' E) = _
  rw [h.measureReal_preimage he.nullMeasurableSet,← integral_indicator_one he,hi]
  rfl

/-- `sec:setproof`. Conditional size gives exact size for every candidate
whose transverse signal is zero, including the true direction. -/
theorem exclusion_null (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    {t : ℝ} (ht : (p t).1^2 + (p t).2^2 = 1) (hz : transverse R v (p t) = 0)
    (u : Fin k → ℝ) :
    (signalLaw R u v).real (accepted (confidence φ p) t)ᶜ = α := by
  rw [exclusion hb R u v ht, hz, meanPower, zero_smul]
  exact condSimilar_null hs _

/-- `cor:inversion`. The inclusion probability comparison holds at
every candidate, with equality at zero transverse mean. -/
theorem exclusion_gain (imp : Improvement k α ξ φ ψ δ)
    (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    (R : ℝ) (hu : colSq u = 1) (hv : v.1^2 + v.2^2 = 1)
    {t : ℝ} (ht : (p t).1^2 + (p t).2^2 = 1) :
    δ * transverse R v (p t)^2 * Real.exp (-(R^2)/2) ≤
      (signalLaw R u v).real (accepted (confidence ψ p) t)ᶜ -
        (signalLaw R u v).real (accepted (confidence φ p) t)ᶜ := by
  by_cases hz : transverse R v (p t) = 0
  · rw [exclusion_null imp.binary imp.size ht hz, exclusion_null hb hs ht hz,hz]
    simp
  rw [exclusion imp.binary R u v ht, exclusion hb R u v ht]
  have h := imp.gain _ (axial R v (p t)) u hu hz
  rw [gainFloor,signal_square R hv ht] at h
  exact h

/-- `cor:inversion`. Coverage at the true line in any continuous path. -/
theorem true_coverage (hb : φ.Binary) (hs : CondSimilar α (asTest φ k))
    (R : ℝ) (u : Fin k → ℝ) (hp : Continuous p)
    {t : ℝ} (ht : (p t).1^2 + (p t).2^2 = 1) :
    (signalLaw R u (p t)).real {D | t ∈ candidates (confidence φ p) D} = 1-α :=
  coverage (measurable_confidence φ hp)
    (exclusion_null hb hs ht (by unfold transverse; ring) u)

end CLRT.Inversion
