module

public import CLRT.RateMaximin
public import CLRT.RotationAverage
public import CLRT.RateUpper
public import CLRT.FloorAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Rates
open FirstOrder
open RotationAverage (average)

/-- `sec:rates`. Every feasible rule can be replaced by an invariant
one at the same WAP. This applies to each coefficient density and R
simultaneously. -/
theorem symmetrize {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (hw : feasible C n hα ψ) :
    feasible C n hα (average ψ) ∧ invariant (average ψ) ∧
      ∀ w R, fixedWAP C w (average ψ) R = fixedWAP C w ψ R :=
  ⟨RotationAverage.weaklyImproves C ψ (knownRule n hα) hw,
    RotationAverage.invariant ψ, RotationAverage.average_WAP ψ C⟩

/-- `sec:rates`. A_R ≤ I_R without restricting the WAP comparison class. -/
theorem A_le_I (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (R : ℝ) :
    A C n hα w R ≤ I C n hα R := by
  refine csSup_le ⟨_,_,feasible_self C n hα,rfl⟩ ?_
  rintro _ ⟨ψ,hψ,rfl⟩
  obtain ⟨hf,hin,he⟩ := symmetrize hψ
  rw [← he]
  exact invariant_wap_bound hf hin hn hi R

/-- `sec:rates`. I_R equals the largest gain that can be guaranteed
over directions for a chosen pair on the sphere. -/
theorem maximin_eq_I (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (R : ℝ) : maximin C n hα R = I C n hα R := by
  refine le_antisymm (csSup_le ⟨_,_,feasible_self C n hα,0,R,by simp,rfl⟩ ?_)
    (I_le_maximin C n hα R)
  rintro _ ⟨ψ,hw,a,b,hR,rfl⟩
  obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
  obtain ⟨hf,hin,_⟩ := symmetrize hw
  have h := le_I hf hin hR hu
  have he := RotationAverage.average_power (asTest (knownRule n hα) (n+2)) a b u hu
  rw [RotationAverage.average_fixed] at he
  have hle := worst_le_average (hα := hα) ψ a b
  change _ ≤ _ - (∫ v, (∫ y, (asTest (knownRule n hα) (n+2)).reject y
    ∂columnsLaw (a • v) (b • v)) ∂directions (n+2)) at hle
  rw [← RotationAverage.average_power ψ a b u hu,← he] at hle
  exact hle.trans h


/-- The first three limits in `eq:logpower` reduced to the upper
inequality in `eq:uniformsharp`. The test construction, direction
averaging and the density lower bound have all been instantiated. -/
theorem limits_of_upper (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    (hu : UniformUpper C n hα) :
    Tendsto (fun R => Real.log (G C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (I C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (A C n hα w R) / R^2) atTop (𝓝 (-(1/4))) := by
  obtain ⟨κ,hκ,hlo⟩ := Floor.average_lower C n hα ht.le hn hi
  exact power_limits hκ (Eventually.of_forall (A_le_I C n hα hn hi))
    (Eventually.of_forall (I_le_G C n hα)) hlo hu.G_bound

end CLRT.Rates
