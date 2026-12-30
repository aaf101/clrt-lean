module

public import CLRT.LocalCubeSup
public import CLRT.SmallShiftTaylorRate
public import CLRT.DisagreementShell

/-! A second derivation of the power and disagreement exponents. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Upper
open Rates FirstOrder

/-- `eq:logpower` and the upper bound in `eq:uniformsharp`.
Use the Taylor argument on a shrinking cube, a second Taylor estimate
for arbitrarily small first means, and the shell sum for disagreement. -/
theorem taylor_rates (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) :
    Tendsto (fun R => Real.log (G C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (I C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (A C n hα w R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (D C n hα R) / R^2) atTop (𝓝 (-(1/6))) ∧
    UniformUpper C n hα := by
  have hu := SmallShift.normalized C n hα (cube_sup C n hα ht)
  obtain ⟨hG,hI,hA⟩ := limits_of_upper C n hα ht hn hi hu
  obtain ⟨_,_,_,hf,_,_,_,hl⟩ := Swap.common_lower n hα ht.le
  exact ⟨hG,hI,hA,hl.D_log (hf C) (disagreement_shell C n hα ht).2,hu⟩

end CLRT.Upper
