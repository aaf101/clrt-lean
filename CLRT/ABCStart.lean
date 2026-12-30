module

public import CLRT.ABCStartDefs
public import CLRT.ABCPositive
public import CLRT.ABCIdentity
public import CLRT.ABCGainIntegral
import Mathlib.Tactic.FunProp

/-! The initial identity for all five summands in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {α D v ε ν c L l : ℝ} {n : ℕ} {C : Coordinates}
  {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test (Columns (n+2))}
  {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

private theorem holds_family (a : Part ((Fin (n+2) → ℝ) × ℝ))
    (b : ℕ → ℝ → Part (Columns (n+2) × ℝ × ℝ × ℝ)) (G : ℂ → ℂ)
    (ha : Integrable (fun p => a.F p l) a.μ)
    (hb : ∀ i, ∀ σ ∈ Icc (-1:ℝ) 1, Integrable (fun p => (b i σ).F p l) (b i σ).μ)
    (hs : (∫ p, a.F p l ∂a.μ) +
      (((∫ p, (b 1 1).F p l ∂(b 1 1).μ) + (∫ p, (b 1 (-1)).F p l ∂(b 1 (-1)).μ)) +
        ((∫ p, (b 2 1).F p l ∂(b 2 1).μ) + (∫ p, (b 2 (-1)).F p l ∂(b 2 (-1)).μ))) = G l) :
    Holds (family a b) G l := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  constructor
  · intro i
    cases i
    · exact ha
    · exact hb 1 1 hp
    · exact hb 1 (-1) hm
    · exact hb 2 1 hp
    · exact hb 2 (-1) hm
  · rw [Side.sum]
    exact hs

/-- The gain and the four contributions from the boundary gap are
integrable and sum to the analytic right side for scales just below one. -/
theorem start (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (he : v*(1+Real.exp ε)<1) (ho : ∀ z ∈ V, 0 < (exponent ν z).re)
    (hL : 1 ≤ L) (hf : Rates.feasible C n hα ψ)
    (a : Part ((Fin (n+2) → ℝ) × ℝ)) (b : ℕ → ℝ → Part (Columns (n+2) × ℝ × ℝ × ℝ))
    (ha : a.μ = gainLaw (n+2) v)
    (ha' : a.F = gainSide ψ (clrtLevel n hα).1 s (fun z => H s w ν D z (n+2)))
    (hb : ∀ i σ, (b i σ).μ = lossLaw (n+2) v)
    (hb' : ∀ i σ, (b i σ).F = lossSide n hα ψ s (fun z => Ji s w ν D z i) i σ) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), Holds (family a b)
      (fun z => right n α ψ (clrtLevel n hα).1 (s z) z (exponent ν z) (w z) v D) t := by
  have hz₀ : ((1:ℝ):ℂ) ∈ V := h.contains ⟨1,⟨le_rfl,hL⟩,rfl⟩
  have hz : ∀ᶠ t : ℝ in 𝓝 1, (t:ℂ) ∈ V :=
    Complex.continuous_ofReal.continuousAt.eventually (h.opened.eventually_mem hz₀)
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT hD.2] with t ht hl
  have hc : ContinuousOn (fun p : ℝ × ℝ => A s w t p.1 p.2) (Icc 0 D ×ˢ Icc 0 v) :=
    (A_continuous h hw hv.1 he).comp (f := fun p : ℝ × ℝ => (((t:ℂ),p.1),p.2))
      (by fun_prop) (fun _ hp => ⟨⟨ht,hp.1⟩,hp.2⟩)
  have hi := (left_integrable h hw hD hv he ho hl ht hf).1
  obtain ⟨hg,heg⟩ := gain_integral ψ (clrtLevel n hα).1 hD.1 hi
  have hj (i : ℕ) (σ : ℝ) (hσ : σ ∈ Icc (-1:ℝ) 1) :=
    lossTerm_integrable n hα ψ hD hv hl (h.strip _ ht).1 (ho _ ht) hc i hσ
  have heq := identity h hw hD hv he ho hl ht hf
  dsimp only at heq
  rw [heg,loss_representation n hα ψ hD hv hl (h.strip _ ht).1 (ho _ ht) hc,
    four_integral hj] at heq
  refine holds_family a b _ ?_ ?_ ?_
  · rw [ha,ha']
    exact hg
  · intro i σ hσ
    rw [hb,hb']
    exact hj i σ hσ
  · simp only [ha,ha',hb,hb']
    exact heq

end CLRT.ABC
