module

public import CLRT.RateComparison
import Mathlib.Tactic.NormNum

/-!
# From null disagreement to the supremum rate

Appendix `sec:logproof` obtains the lower bound at null means with a
single feasible rule. The matching upper bound concerns the supremum
over the entire comparison class and the full sphere. The same two
bounds thus determine both logarithmic limits.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace CLRT.Swap
open Rates

/-- The null lower bound in `thm:log`. The rule precedes the choice of
tolerance. The radius threshold is independent of the unit direction. -/
def NullLower (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
    Real.exp (-(1/6+ε)*R^2) ≤ disagreement (columnsLaw 0 (R • u))
      (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))

/-- The upper estimate for the full supremum in `eq:logpower`. -/
def DUpper (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
    D C n hα R ≤ Real.exp (-(1/6-ε)*R^2)

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test Data}

private theorem null_le_D (hψ : Rates.feasible C n hα (asTest ψ (n+2))) (R : ℝ)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    disagreement (columnsLaw 0 (R • u)) (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) ≤
      D C n hα R := by
  have h := le_D hψ (a := 0) (b := R) (R := R) (by simp) hu
  rw [zero_smul] at h
  exact h

/-- Appendix `sec:logproof`. Every null comparison at a unit direction
is among the values entering the supremum defining D. -/
theorem NullLower.D_lower (hl : NullLower n hα ψ)
    (hψ : Rates.feasible C n hα (asTest ψ (n+2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, Real.exp (-(1/6+ε)*R^2) ≤ D C n hα R := by
  intro ε hε
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  filter_upwards [hl ε hε] with R hR
  exact (hR u hu).trans (null_le_D hψ R u hu)

/-- Last limit of `eq:logpower` given the two exponential estimates. -/
theorem NullLower.D_log (hl : NullLower n hα ψ)
    (hψ : Rates.feasible C n hα (asTest ψ (n+2))) (hu : DUpper C n hα) :
    Tendsto (fun R => Real.log (D C n hα R) / R^2) atTop (𝓝 (-(1/6))) :=
  log_limit (hl.D_lower hψ) hu

/-- The same logarithmic coefficient for the null disagreement in
`thm:log`, even when the unit direction varies with the radius. -/
theorem NullLower.null_log_path (hl : NullLower n hα ψ)
    (hψ : Rates.feasible C n hα (asTest ψ (n+2))) (hu : DUpper C n hα)
    (u : ℝ → Fin (n+2) → ℝ) (hv : ∀ R, colSq (u R) = 1) :
    Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
      (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2) atTop (𝓝 (-(1/6))) := by
  apply log_limit
  · intro ε hε
    filter_upwards [hl ε hε] with R hR
    exact hR (u R) (hv R)
  · intro ε hε
    filter_upwards [hu ε hε] with R hR
    exact (null_le_D hψ R (u R) (hv R)).trans hR

/-- The fixed-direction null disagreement rate in `thm:log`. -/
theorem NullLower.null_log (hl : NullLower n hα ψ)
    (hψ : Rates.feasible C n hα (asTest ψ (n+2))) (hu : DUpper C n hα)
    (v : Fin (n+2) → ℝ) (hv : colSq v = 1) :
    Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • v))
      (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2) atTop (𝓝 (-(1/6))) :=
  hl.null_log_path hψ hu (fun _ => v) (fun _ => hv)

/-- Section `sec:rates`. The comparison class always includes the CLRT. -/
theorem D_nonneg (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :
    0 ≤ D C n hα R := by
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  exact (disagreement_mem _ _ _).1.trans
    (le_D (feasible_self C n hα) (a := 0) (b := R) (R := R) (by simp) hu)

/-- The exponential upper bound in `thm:log` suffices for the
negligibility condition of `prop:switch`, independently of the lower bound. -/
theorem DUpper.negligible (hu : DUpper C n hα) :
    Tendsto (fun R => R^2 * D C n hα R) atTop (𝓝 0) :=
  exponential_negligible (c := 1/6-1/12) (by norm_num) (Eventually.of_forall (D_nonneg C n hα))
    (hu (1/12) (by norm_num))

end CLRT.Swap
