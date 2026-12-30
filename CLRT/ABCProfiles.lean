module

public import CLRT.ABCLag
public import CLRT.ABCProfile

/-! The simultaneous gain and loss profiles from `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {c L ν ε D v : ℝ}

/-- `lem:singularity`. All three kernels have the same lower and upper
amplitude constants, threshold and open neighborhood of the scale interval. -/
theorem lag_profiles (k : ℕ) (h : Branch V s c L) (hw : Solution V F s w c D ν ε)
    (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (ht : ∀ z ∈ V, D < z.re) :
    ∃ U : Set ℂ, IsOpen U ∧ scales L ⊆ U ∧ U ⊆ V ∧
      ∃ b M N : ℝ, Profile U s (fun z => 1-1/z) ν v b M N (fun z => H s w ν D z k) ∧
        ∀ i ∈ Icc (1:ℕ) 2, Profile U s id ν v b M N (fun z => Ji s w ν D z i) := by
  obtain ⟨U,ho,hi,hu,b,M,N,hb,hM,hN,hK⟩ := lag_regular k h hw hd hν hv he
  have h' := h.restrict ho hi hu
  have hm (z : ℂ) (hz : z ∈ U) : 0 < z.re := hd.1.trans (ht z (hu hz))
  have hp (z : ℂ) (hz : z ∈ U) := exponent_pos hν (hm z hz)
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv,Kummer.amplitude_radius hv he⟩
  refine ⟨U,ho,hi,hu,b,M,N,?_,?_⟩
  · exact ⟨ho,h'.strip,hp,h'.analytic,phase_H_analytic.mono hm,h'.real,hv',hb,hM,hN,
      fun P _ hx => (H_analytic h hw hd.1 hν hv he ht k P hx).mono hu,
      fun W hW hsub => H_bounded h hw hd.1 hν hv he hW (hsub.trans hu)
        (fun _ hz => ht _ (hu (hsub hz))) k,
      fun P hP x hx => (hK P hP x hx).1⟩
  · intro i hI
    exact ⟨ho,h'.strip,hp,h'.analytic,fun _ _ => analyticAt_id,h'.real,hv',hb,hM,hN,
      fun P _ hx => (Ji_analytic h hw hd.1 hν hv he ht i P hx).mono hu,
      fun W hW hsub => Ji_bounded h hw hd.1 hν hv he hW (hsub.trans hu)
        (fun _ hz => ht _ (hu (hsub hz))) i,
      fun P hP x hx => (hK P hP x hx).2 i hI⟩

end CLRT.ABC
