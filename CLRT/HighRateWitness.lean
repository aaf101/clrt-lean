module

public import CLRT.HighRateDefs
public import CLRT.ArcDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Using one fixed invariant rule for all lower bounds in `thm:rates` (ii). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.High
open Rates FirstOrder

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test Data}

/-- The same statistic-based rule works for all coordinates, radii and
directions. Its lower bound applies to both signs of each mean. -/
structure Witness (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (d : ℝ) : Prop where
  binary : ψ.Binary
  similar : CondSimilar α (asTest ψ (n+2))
  strict : ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
    meanPower (knownRule n hα) a b u < meanPower ψ a b u
  positive : 0 < d
  band : ∀ R : ℝ, 4 ≤ R → ∀ a b : ℝ, a^2+b^2 = R^2 → |a| ∈ Icc (1:ℝ) 2 →
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      d/R^4 ≤ gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1

variable {d : ℝ}

/-- On the full class in `cor:setsrate`, the witness is a single binary,
rotation-invariant, separately sign-symmetric test. -/
theorem Witness.rule (h : Witness n hα ψ d) (C : Coordinates) :
    Arc.Rule C n hα (asTest ψ (n+2)) := by
  apply Arc.Rule.of_data h.binary
  apply (feasible_iff C n hα _).mpr
  constructor
  · rintro ⟨β,π⟩ (rfl : β = C.β₀)
    simpa [power,structuralLaw] using (condSimilar_null h.similar (C.r₂ • π)).le
  intro β π hβ
  change power _ (asTest (knownRule n hα) (n+2)) _ ≤ _
  by_cases hp : π = 0
  · subst π
    simp only [power,structuralLaw,smul_zero]
    exact le_of_eq ((condSimilar_null (known_clrt_condSimilar n hα) 0).trans
      (condSimilar_null h.similar 0).symm)
  rw [structural_power C _ _ hp,structural_power C _ _ hp]
  exact (h.strict _ _ _ (direction_unit hp) ((C.identified_iff _ _).mpr
    ⟨mt (strength_zero_iff _).mp hp,hβ⟩)).le

/-- `eq:reserve` on the fixed absolute-shift band supplies the same
order of gain at every point of that band. -/
theorem Reserve.witness (h : Reserve n hα) : ∃ ψ d, Witness n hα ψ d := by
  obtain ⟨ψ,hb,hs,hstrict,c,hc,hg⟩ := h
  refine ⟨ψ,c*Real.exp (-2)/16,hb,hs,hstrict,by positivity,?_⟩
  intro R hr a b he ha u hu
  have hR : 0 < R := by linarith
  have h₁ := ha.1
  have h₂ := ha.2
  have hl : 1 ≤ |b| := by nlinarith [sq_abs a,sq_abs b,abs_nonneg b]
  have hu' : |b| ≤ R := by nlinarith [sq_abs b,sq_nonneg a]
  have hnum : c*Real.exp (-2) ≤ c*|a|^2 * Real.exp (-(|a|^2)/2) *
      Real.cosh (|a| * zStar hα) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _))
    exact mul_le_mul (le_mul_of_one_le_right hc.le (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  have hpow := hg |a| |b| (abs_nonneg _) (abs_nonneg _) (by linarith) u hu
  rw [meanPower_abs _ _ _ hu,meanPower_abs _ _ _ hu] at hpow
  apply le_trans _ hpow
  rw [show c*Real.exp (-2)/16/R^4 = c*Real.exp (-2)/(2*R)^4 by ring]
  exact div_le_div₀ (hnum.trans' (by positivity)) hnum (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- `thm:rates` (ii) at the single shift a=1, uniformly over directions. -/
theorem Witness.I_lower (h : Witness n hα ψ d) (C : Coordinates) {R : ℝ} (hr : 4 ≤ R)
    {u : Fin (n+2) → ℝ} (hu : colSq u = 1) :
    let b := Real.sqrt (R^2-1)
    let g := gain (columnsLaw ((1:ℝ) • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1
    d/R^4 ≤ g ∧ g ≤ I C n hα R := by
  have he : 1^2 + Real.sqrt (R^2-1)^2 = R^2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hf := h.rule C
  exact ⟨h.band R hr _ _ he (by norm_num) u hu,le_I hf.feasible hf.invariant he hu⟩

end CLRT.High
