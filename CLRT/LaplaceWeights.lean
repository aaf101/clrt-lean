module

public import CLRT.LaplaceCalibration
public import CLRT.VolterraCancellation
public import CLRT.RateThreshold

/-! Specialization of the Volterra equations to the CLRT in `lem:flat`. -/

@[expose] public section
noncomputable section
open Set Metric Filter Topology CLRT.Kummer
namespace CLRT.Volterra

/-- `lem:flat`, `eq:volterra`. For the actual CLRT at k = n+2, the
analytic density in the cutoff expansion gives a single family of
weights that cancels all coefficients at every total lag on [0,d]. -/
theorem moving_cutoff (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) (L : ℝ) {d ε : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    let c := zStar hα^2
    let ν := (n:ℝ)+1
    let F := Laplace.C₀ n hα
    ∃ U s w, Branch U s c L ∧ Solution U F s w c d ν ε ∧
      ∀ z ∈ U, d < z.re ∧ ∀ x ∈ Icc 0 d, ∀ j : ℕ,
        B (s z) (z-x) c (fun m => w z m x) j + (x:ℂ) * (∫ t in (0:ℝ)..1,
          (t:ℂ)^(exponent ν z-1) * lagCoeff F (s z) z c (w z) j (t*x) ((1-t)*x)) = 0 := by
  obtain ⟨hf,h₀,hr,_⟩ := Laplace.lemma_cal n hα
  exact cancelling_weights L ((threshold_regimes hα).1.mp ha) hd (by positivity) he
    hf h₀ (fun _ hx => hr _ ⟨hx.1,hx.2.trans_lt hd.2⟩)

end CLRT.Volterra
