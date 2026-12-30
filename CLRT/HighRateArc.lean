module

public import CLRT.HighRateUpper
public import CLRT.HighRateWitness
public import CLRT.ArcSetHigh
public import CLRT.ArcBounds
import Mathlib.Tactic.Linarith

/-! Rates for the common test in `cor:setsrate`, above the threshold. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Real ENNReal
namespace CLRT.High
open Rates FirstOrder Inversion

variable {n l : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test Data} {d : ℝ}

/-- `sec:arcproof`. Supply the upper and lower inputs on the full class
of binary, invariant, separately sign-symmetric tests of the columns. -/
theorem arc_inputs (hf : Fisher n hα) (h : Witness n hα ψ d) (C : Coordinates) :
    Arc.HighInputs C n hα := by
  obtain ⟨K,γ,hK,hγ,he⟩ := hf.envelope
  refine ⟨⟨K,γ,hK,hγ,?_⟩,asTest ψ (n+2),h.rule C,d,h.positive,?_⟩
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
    intro τ hτ u hu a b hab _
    exact he C τ hτ.feasible hτ.invariant R hr a b hab u hu
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with R hr
    intro u hu a b hab ha _
    exact h.band R hr a b hab (by rw [abs_of_nonneg (zero_le_one.trans ha.1)]; exact ha) u hu

/-- `cor:setsrate`. Use the same reserve rule as in the coefficient
average, with a bound uniform over true lines. -/
theorem Witness.arc_rate (h : Witness n hα ψ d) (hf : Fisher n hα) (C : Coordinates) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 → ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
        let g := Arc.reduction (clrtLevel n hα).1 (asTest ψ (n+2)) R u v
        d/R^5 ≤ g ∧ g ≤ Arc.best C n hα Arc.reduction R u v ∧
          Arc.best C n hα Arc.reduction R u v ≤ M/R^5 := by
  obtain ⟨_,_,_,M,_,hM,hb⟩ := Arc.above (arc_inputs hf h C)
  have hr := h.rule C
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,eventually_ge_atTop (4:ℝ)] with R hb' hR
  intro u hu v hv
  refine ⟨?_,(Arc.best_bounds (obj := Arc.reduction) hr
    (fun _ hχ => Arc.reduction_bound hχ R hu hv)).1,(hb' u hu v hv).2.2⟩
  rw [Arc.center_reduction hr R hu hv]
  refine le_add_of_le_of_nonneg (Arc.core_lower hR
    (fun a b => feasible_nonneg hr.feasible a b u hu) (Arc.gain_continuous _ _ _) ?_)
    (integral_nonneg fun _ => feasible_nonneg hr.feasible _ _ _ hu)
  intro a b hab ha _
  exact h.band R hR a b hab (by rw [abs_of_nonneg (zero_le_one.trans ha.1)]; exact ha) u hu

/-- Relative version of `cor:setsrate` using the expected CLRT arc length. -/
theorem Witness.relative_rate (h : Witness n hα ψ d) (hf : Fisher n hα) (C : Coordinates)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) {v : ℝ × ℝ} (hv : v.1^2+v.2^2 = 1) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      Arc.best C n hα Arc.reduction R u v / Arc.expected (clrtLevel n hα).1 R u v ∈
        Icc (c/R^4) (M/R^4) :=
  Arc.relative_above (arc_inputs hf h C) hu hv

open Raw in
/-- `cor:setsrate`. For the very same rule inverted in the original
data, the interval comparison uses the design-adjusted signal length. -/
theorem Witness.raw_bound (h : Witness n hα ψ d) (C : Coordinates)
    (Z : Matrix (Fin (n+2+l)) (Fin (n+2)) ℝ) (hz : Function.Injective Z.mulVec)
    (β : ℝ) (a : Fin (n+2) → ℝ) (J : Set ℝ) (hJ : volume J < ∞) :
    length (rawLaw C Z (β,a)) (volume.restrict J)
      (symmDiff (rawConfidence C Z ψ) (rawConfidence C Z (knownRule n hα))) ≤
      volume.real J * D C n hα (strength (designEquiv Z hz a) * axisNorm C β) := by
  have hr := h.rule C
  rw [← Arc.rawSet_data]
  exact Arc.raw_bound hr.binary hr.feasible Z hz β a J hJ

end CLRT.High
