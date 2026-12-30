module

public import CLRT.OracleInput
public import CLRT.OracleProjection
public import CLRT.OracleChord
public import CLRT.OracleMoment

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Oracle

variable {k : ℕ} {α : ℝ} {ψ φ : Test (Columns k)}

private theorem first_moment (u m : Fin k → ℝ) (hu : colSq u = 1)
    (he : ∀ S T, φ.reject (-S,T) = φ.reject (S,T))
    (hs : (∫ p, ψ.reject p ∂columnsLaw 0 m) = ∫ p, φ.reject p ∂columnsLaw 0 m)
    (hg : ∀ a : ℝ, (∫ p, φ.reject p ∂columnsLaw (a • u) m) ≤
      ∫ p, ψ.reject p ∂columnsLaw (a • u) m) :
    (∫ p, ψ.reject p * X u p ∂columnsLaw 0 m) = 0 := by
  have hd := moment_zero (X u) (measurable_X u) (integrable_exp u m) (difference ψ φ)
    (fun a => by
      rw [← projected_tilt _ hu, difference_power, difference_power, hs]
      linarith [hg a])
  have h0 : (∫ p, X u p ∂columnsLaw 0 m) = 0 := by
    let one : Test (Columns k) := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    simpa only [one, one_mul] using odd_moment u m one (fun _ _ => rfl)
  rw [difference_moment, h0, odd_moment u m φ he] at hd
  linarith

/-- `cor:rate`, Appendix A.3. With known covariance the power of every
weak improvement is bounded by the oracle that knows the direction.
The competitor is an arbitrary test of the two columns. -/
theorem known_direction (n : ℕ) (hα : α ∈ Ioo (0 : ℝ) 1) (C : Coordinates)
    (τ : Test (Columns (n+2))) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (a b : ℝ) :
    let φ := asTest (knownRule n hα) (n+2)
    WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) τ φ →
    (∫ p, φ.reject p ∂columnsLaw (a • u) (b • u)) ≤
      (∫ p, τ.reject p ∂columnsLaw (a • u) (b • u)) ∧
    (∫ p, τ.reject p ∂columnsLaw (a • u) (b • u)) ≤ 1 - FirstOrder.miss (zStar hα) a := by
  intro φ hw
  have hs : CondSimilar α φ := known_clrt_condSimilar n hα
  have hτ := condSimilar_of_similar C (similar_of_weak_improvement C hs hw) ⟨hα.1.le, hα.2.le⟩
  have hg := fun r => all_shifts C hs hw u r b
  refine ⟨hg a, ?_⟩
  have he := (condSimilar_null hτ (b • u)).trans (condSimilar_null hs (b • u)).symm
  have hm := first_moment u (b • u) hu
    (fun S T => (separate_signs (knownRule n hα) S T).1) he hg
  rw [← oracle_power u hu (zStar hα) a (b • u), projected_tilt u hu, projected_tilt u hu]
  refine chord_bound (X u) (integrable_X u (b • u)) a (integrable_lr u (b • u) a)
    τ (oracle u (zStar hα)) (zStar_spec hα).1 (fun _ => rfl) ?_ ?_
  · exact (condSimilar_null hτ _).trans (oracle_size hα u hu _).symm
  · exact hm.trans (odd_moment _ _ _ (oracle_even _ _)).symm

end CLRT.Oracle
