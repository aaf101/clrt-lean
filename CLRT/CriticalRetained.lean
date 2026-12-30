module

public import CLRT.CriticalFive
public import CLRT.CriticalInstantiate
public import CLRT.CriticalTerms
public import CLRT.CriticalGainPiece
public import CLRT.CriticalLossPiece
public import CLRT.CriticalLossMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing from the angle identities to a loss bound at the threshold. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric CLRT.ABC CLRT.Volterra CLRT.FirstOrder
namespace CLRT.Critical

variable {n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R δ N D ε r b M P₀ : ℝ}
  {U : Set ℂ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

/-- An actual loss kernel has an absolutely convergent adjusted endpoint
integral on a neighborhood of one. The same fixed cutoffs apply to the
gain and to all four loss integrals, including both phases. -/
theorem retained (hf : Rates.feasible C n hα ψ) (ht : α = alphaZero)
    (h : CriticalBranch U s) (hw : Solution U (Laplace.C₀ n hα) s w 1 D ((n:ℝ)+1) ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hd : D ∈ Ioc (0:ℝ) (1/4)) (hr : ∀ z ∈ U, D < z.re)
    (hη : η ∈ Ioc (0:ℝ) 1) (hR : knownCritical n α 0 ≤ R)
    (hv' : Real.sqrt v ≤ 1/256) (hcut : Real.exp (-η*R) ≤ v)
    (hN : 2*N ≤ R) (hδ : 2*η ≤ δ) (hc : Cutoffs 1 r b M δ P₀)
    (hA : Regular s (fun z => 1-1/z) ((n:ℝ)+1) v r b M δ P₀ N
      (fun z => H s w ((n:ℝ)+1) D z (n+2)))
    (hB : ∀ i ∈ Icc (1:ℕ) 2, Regular s id ((n:ℝ)+1) v r b M δ P₀ N
      (fun z => Ji s w ((n:ℝ)+1) D z i)) :
    ∀ᶠ z in 𝓝 (1:ℂ), IntegrableOn
      (fun p => (lossCut v η R p:ℂ)^(s z+1) *
        lossAngle n hα ψ (fun y => Ji s w ((n:ℝ)+1) D y 1) 1 1 p z 0)
      (lossB (n+2) R) (lossBaseLaw (n+2)) := by
  let ν := (n:ℝ)+1
  have hν : 0 < ν := by unfold ν; positivity
  have hR' := (critical_positive n hα 0).trans_le hR
  have hD : D ∈ Ioo (0:ℝ) 1 := ⟨hd.1,hd.2.trans_lt (by norm_num)⟩
  have hv₀ : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans_lt (by norm_num)⟩
  let a := gainLayout hf hv₀ hη.1 hR' hcut
  let l := fun (i : ℕ) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) =>
    lossLayout n hα ψ i hσ hv₀ hη.1 hR hv' hcut
  let A := a.piece s (fun z => 1-1/z) ν (fun z => H s w ν D z (n+2)) h.base
  let B := fun i σ hσ => (l i σ hσ).piece s id ν (fun z => Ji s w ν D z i) h.base
  have ha : A.Valid r b M δ P₀ :=
    a.valid h.base hv₀.2 hA
      (gainLayout_large hf hv₀ hη.1 hR' hcut (by linarith) (by linarith [hη.1]))
      (critical_gain_estimates hf h hw hD hν hv.1 he hη.1 hR' hcut)
  have hb (i : ℕ) (hi : i ∈ Icc (1:ℕ) 2) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) :
      (B i σ hσ).Valid r b M δ P₀ :=
    (l i σ hσ).valid h.base hv₀.2 (hB i hi)
      (lossLayout_large n hα ψ i hσ hv₀ hη.1 hR hv' hcut hN hδ)
      (loss_estimates n hα ψ i hσ h hw hD hν hv.1 he hη hR hv' hcut hr)
  have hall (i : Side) : (five A B i).Valid r b M δ P₀ := by
    cases i
    · exact ha
    · exact hb 1 (by norm_num) 1 (by norm_num)
    · exact hb 1 (by norm_num) (-1) (by norm_num)
    · exact hb 2 (by norm_num) 1 (by norm_num)
    · exact hb 2 (by norm_num) (-1) (by norm_num)
  have hfull := five_extend hα ht ψ h hw hv he hd hc (five A B) hall (by
    intro t hz ht' x hx
    rw [Side.sum]
    exact angle_identity hf h hw hv he hd hν hz ht' hx)
  exact hfull.mono fun z hz => hz .firstPlus

end CLRT.Critical
