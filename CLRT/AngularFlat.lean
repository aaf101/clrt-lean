module

public import CLRT.AngularFlatError
public import CLRT.AngularLagAssemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Flatness for the moving critical value

The weights are fixed before the scale, the signal and the boundary
coordinate. The coefficient bound and both endpoint corrections use
the same real part of the scale in their leading exponent.
-/

@[expose] public section
noncomputable section
open Set Filter Topology CLRT.Kummer
namespace CLRT.Volterra

variable {α d v ε : ℝ}

/-- Appendix `sec:logproof`, `lem:flat`. Uniform exponential
cancellation for the actual CLRT. The case k = n+2 has ν = n+1.
The coefficient growth bound holds for each prescribed ε with
the stated geometric margin. -/
theorem lemma_flat (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ha : α < alphaZero)
    (L : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hε : 0 < ε) (he : v*(1+Real.exp ε)<1) :
    let c := zStar hα^2
    let ν := (n:ℝ)+1
    let F := Laplace.C₀ n hα
    ∃ V s w, Branch V s c L ∧ Solution V F s w c d ν ε ∧
      (∀ z ∈ V, d < z.re ∧ 0 < (exponent ν z).re) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
        ∀ z ∈ V, ∀ U ∈ Icc (0:ℝ) q,
          ‖boundaryWeight (s z) z (knownCritical n α q) (exponent ν z) (w z) v d q U‖ ≤
            M*Real.exp (-min (d*q) (v*U*z.re)/2 + M*Real.sqrt q) := by
  intro c ν F
  have hc := (threshold_regimes hα).1.mp ha
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨hf,h₀,hr,_⟩ := Laplace.lemma_cal n hα
  obtain ⟨V,s,w,hb,hw⟩ := volterra L hc hd hν hε hf h₀
    (fun _ hx => hr _ ⟨hx.1,hx.2.trans_lt hd.2⟩)
  obtain ⟨D,a,S,p,hD,hsub,h₁,h₂,hp,h⟩ := hb.flat_domain hd hν
  obtain ⟨W,hW,hb'⟩ := hw.growth
  obtain ⟨C,hC,hu⟩ := outer_density_bound n hα hd hv hW.le he h₁ h₂ hp
  obtain ⟨K,hK,hv'⟩ := angular_outer n hα hd hv he hW.le h₁ h₂
  obtain ⟨M,hM,hs⟩ := flat_error hC hK h₁
  refine ⟨D,s,w,hD,hw.restrict hsub,?_,M,hM,?_⟩
  · intro z hz
    obtain ⟨hl,_,hω,_⟩ := h z hz
    exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ h₁) hl,h₁.trans_le hω⟩
  filter_upwards [hu] with q hq
  intro z hz U hU
  obtain ⟨hl,hS,hω,hs₀,hs₁⟩ := h z hz
  have hz' := hsub hz
  have hsmall := (hD.small z hz).le
  have hstrip := hD.strip z hz
  obtain ⟨hcont,houter⟩ := hq (s z) z (exponent ν z) hsmall hs₀ hs₁ hl hS hω (w z)
    (hw.cont z hz') (hb' z hz') (hw.equation z hz') U hU
  have herr := hv' hsmall hstrip.1 hstrip.2 hl hS hω (w z)
    (hw.cont z hz') (hb' z hz') q U hU hcont
  exact hs (hU.1.trans hU.2) herr houter

end CLRT.Volterra
