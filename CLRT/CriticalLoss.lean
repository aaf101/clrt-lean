module

public import CLRT.CriticalLossIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

variable {n k i : ℕ} {α x η σ R : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {z : ℂ}

/-- Loss-side estimates for the angular decomposition at the transition
in `sec:rapid`, including holomorphy of each discarded part. -/
theorem loss_estimates (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (h : CriticalBranch U s) (hw : Solution U F s w 1 D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (hη : η ∈ Ioc (0:ℝ) 1) (hR : knownCritical n α 0 ≤ R)
    (hv' : Real.sqrt v ≤ 1/256) (hcut : Real.exp (-η*R) ≤ v) (hr : ∀ z ∈ U, D < z.re) :
    CLRT.Critical.Estimates (lossBaseLaw (n+2))
      (lossAngle n hα ψ (fun z => Ji s w ν D z i) i σ) s v (lossCut v η R)
      {p | R ≤ colSq p.1.2/2 ∧ colSq p.1.1 ≤ 16*colSq p.1.2} := by
  obtain ⟨K,hK,hb⟩ := critical_loss_envelope n hα ψ i hσ h hw hd hν hv he hη hR hv' hcut hr
  have hm := fun z hz => lossAngle_measurable n hα ψ i σ hw (z := z) hz hd.1.le
  have ha := fun p x hx => lossAngle_analytic n hα ψ i σ h hw hd.1 hν hv he hr p (x := x) hx
  exact ⟨loss_left h hη.1 hm hb,(discarded_loss_zero h hη.1 hv hm ha hb).1,
    (discarded_loss h hη.1 hv hcut hK hm ha hb).1⟩

end CLRT.ABC

