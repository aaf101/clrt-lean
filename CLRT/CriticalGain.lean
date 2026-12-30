module

public import CLRT.CriticalGainRemainder
public import CLRT.CriticalSplit

/-! Gain estimates for continuation across the threshold in `sec:rapid`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.ABC
open AngularMixture FirstOrder Volterra

variable {n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R : ℝ}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {ν ε D : ℝ}

/-- The gain term meets all the requirements for the critical split of
`eq:ABC`, with no lower bound on the angular exponent stronger than the
one in the critical branch. -/
theorem critical_gain_estimates (hf : Rates.feasible C n hα ψ) (h : CriticalBranch V s)
    (hw : Solution V F s w 1 D ν ε) (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hη : 0 < η) (hR : 0 < R) (hR' : Real.exp (-η*R) ≤ v) :
    Critical.Estimates volume
      (gainAngle ψ (clrtLevel n hα).1 (fun z => H s w ν D z (n+2)))
      s v (fun p => gainCut v η R (Q p)) {p | R ≤ Q p} := by
  let U := V ∩ {z : ℂ | D < z.re}
  have hu : IsOpen U := h.opened.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hi : (1:ℂ) ∈ U := ⟨h.contains,by simpa using hd.2⟩
  have hs : U ⊆ V := inter_subset_left
  have hr : ∀ z ∈ U, D < z.re := fun _ hz => hz.2
  have h' := h.restrict hu hi hs
  have hw' := hw.restrict hs
  refine ⟨gain_left hf h hw hd hν hv he,?_,
    (discarded_gain hf h' hw' hd hν hv he hr hη hR hR').1⟩
  rw [show {p : Fin (n+2) → ℝ | R ≤ Q p}ᶜ = {p | Q p < R} by ext; simp]
  exact (discarded_gain_zero hf h' hw' hd hν hv he hr R).1

end CLRT.ABC
