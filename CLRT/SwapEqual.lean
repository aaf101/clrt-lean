module

public import CLRT.Known
public import CLRT.Rates
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Swap
open Conditional (gaussian)

private def half (ψ χ : Test Data) : Test Data where
  reject y := (ψ.reject y + χ.reject y)/2
  measurable := (ψ.measurable.add χ.measurable).div_const _
  bounds y := by
    obtain ⟨hl,hu⟩ := ψ.bounds y
    obtain ⟨hl',hu'⟩ := χ.bounds y
    exact ⟨by linarith,by linarith⟩

private theorem half_reject {k : ℕ} (ψ χ : Test Data) (p : Columns k) :
    (asTest (half ψ χ) k).reject p =
      ((asTest ψ k).reject p + (asTest χ k).reject p) / 2 := rfl

private theorem half_size {k : ℕ} (ψ χ : Test Data) (t : Fin k → ℝ) :
    conditionalRejection (asTest (half ψ χ) k) t =
      (conditionalRejection (asTest ψ k) t + conditionalRejection (asTest χ k) t)/2 := by
  have hi (φ : Test Data) : Integrable (fun s => (asTest φ k).reject (s,t)) (gaussian 0) := by
    let f : Test (Fin k → ℝ) := ⟨fun s => (asTest φ k).reject (s,t),
      (asTest φ k).measurable.comp (measurable_id.prodMk measurable_const),
      fun _ => (asTest φ k).bounds _⟩
    exact f.integrable _
  simp only [conditionalRejection,half_reject,integral_div,integral_add (hi ψ) (hi χ)]

private theorem point_disagreement (ψ χ φ : Test Data) (hb : φ.Binary) (y : Data) :
    |ψ.reject y - φ.reject y|/2 ≤ |(half ψ χ).reject y - φ.reject y| := by
  rcases hb y with h | h
  · rw [h,sub_zero,sub_zero,abs_of_nonneg (ψ.bounds y).1,abs_of_nonneg ((half ψ χ).bounds y).1]
    simp only [half]
    linarith only [(χ.bounds y).1]
  · rw [h,abs_of_nonpos (sub_nonpos.mpr (ψ.bounds y).2),
      abs_of_nonpos (sub_nonpos.mpr ((half ψ χ).bounds y).2)]
    simp only [half]
    linarith only [(χ.bounds y).2]

private theorem half_disagreement {k : ℕ} (ψ χ φ : Test Data) (hb : φ.Binary)
    (m : Fin k → ℝ) :
    Rates.disagreement (columnsLaw 0 m) (asTest ψ k) (asTest φ k)/2 ≤
      Rates.disagreement (columnsLaw 0 m) (asTest (half ψ χ) k) (asTest φ k) := by
  have hi (τ : Test Data) : Integrable (fun x => |(asTest τ k).reject x -
      (asTest φ k).reject x|) (columnsLaw 0 m) :=
    (((asTest τ k).integrable _).sub ((asTest φ k).integrable _)).abs
  rw [Rates.disagreement,Rates.disagreement,← integral_div]
  exact integral_mono ((hi ψ).div_const 2) (hi _) fun p =>
    point_disagreement ψ χ φ hb (statistic p)

/-- `sec:logproof`. One equal mixture preserves conditional size and
averages powers at every alternative. Because the CLRT is binary, its
disagreement with the mixture is at least half its disagreement with
the exchanged rule under every null law. -/
theorem equal_mix (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ χ : Test Data)
    (hs : CondSimilar α (asTest ψ (n+2))) (ht : CondSimilar α (asTest χ (n+2))) :
    ∃ τ : Test Data, CondSimilar α (asTest τ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, meanPower τ a b u =
        (meanPower ψ a b u + meanPower χ a b u)/2) ∧
      ∀ m, Rates.disagreement (columnsLaw 0 m) (asTest ψ (n+2))
        (asTest (knownRule n hα) (n+2))/2 ≤
        Rates.disagreement (columnsLaw 0 m) (asTest τ (n+2))
          (asTest (knownRule n hα) (n+2)) := by
  refine ⟨half ψ χ,?_,?_,half_disagreement ψ χ _ (clrt_binary (knownCritical_measurable n hα))⟩
  · intro m
    filter_upwards [hs m,ht m] with t hψ hχ
    rw [half_size,hψ,hχ]
    ring
  · intro a b u
    simp only [meanPower,half_reject,integral_div,integral_add
      ((asTest ψ (n+2)).integrable _) ((asTest χ (n+2)).integrable _)]

end CLRT.Swap
