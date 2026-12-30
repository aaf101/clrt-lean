module

public import CLRT.ConventionalFigure
public import CLRT.ConventionalOracle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quantitative comparison to the known-direction benchmark in the
fixed-covariance example after `thm:rates`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Conventional
open Rates FirstOrder Matrix

/-- In the example after `thm:rates`, the maximal fraction of the known-direction advantage has exponent
−1/3 in concentration. The same fixed test attains this exponent for
every nonzero local shift and every direction path. -/
theorem fraction_limit :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement 5 (1/20) 0 (knownRule 3 level_five) ψ δ ∧
      feasible figure 3 level_five (asTest ψ 5) ∧ invariant (asTest ψ 5) ∧
      ∀ h : ℝ, h ≠ 0 → ∀ u : ℝ → Fin 5 → ℝ, (∀ t, colSq (u t) = 1) →
        0 < directionConstant 3 level_five h ∧
        Tendsto (fun t => t * directionGap (n := 3) level_five (u t) h t)
          atTop (𝓝 (directionConstant 3 level_five h)) ∧
        Tendsto (fun t => Real.log (pathGain (n := 3) level_five (u t) h t (asTest ψ 5) /
          directionGap (n := 3) level_five (u t) h t) / t) atTop (𝓝 (-(1/3))) ∧
        Tendsto (fun t => Real.log (pathSup (n := 3) level_five (u t) h t /
          directionGap (n := 3) level_five (u t) h t) / t) atTop (𝓝 (-(1/3))) := by
  obtain ⟨ψ,δ,hψ,hf,hr,_,hlim⟩ := figure_four
  refine ⟨ψ,δ,hψ,hf figure,hr,?_⟩
  intro h hh u hu
  obtain ⟨hp,hs⟩ := (hlim u hu).2 h hh
  have hc := directionConstant_pos 3 level_five hh
  have hd := directionGap_limit (n := 3) level_five u hu h
  exact ⟨hc,hd,log_fraction hc (by norm_num) hp hd,log_fraction hc (by norm_num) hs hd⟩



/-- Signal formula from `eq:experiment` in the fixed-covariance example for every aligned
whitening frame. Neither squared coordinate depends on the sign choice. -/
theorem frame_signal {C : Coordinates} (h0 : C.β₀ = 0)
    (hB : (Raw.columnMatrix C)ᵀ * figureCov * Raw.columnMatrix C = 1)
    (h : ℝ) {t : ℝ} (ht : 0 < t) :
    let β := h / Real.sqrt t
    let a := C.a β (Real.sqrt t)
    let b := C.b β (Real.sqrt t)
    a^2 = h^2 ∧ a^2+b^2 = t * (![β,(1:ℝ)] ᵥ* figureCov⁻¹ ⬝ᵥ ![β,(1:ℝ)]) ∧
      t * (![β,(1:ℝ)] ᵥ* figureCov⁻¹ ⬝ᵥ ![β,(1:ℝ)]) = kmsSignal h t := by
  dsimp only
  have hp := Real.sqrt_pos.mpr ht
  refine ⟨?_,?_,?_⟩
  · simp only [Coordinates.a,h0,sub_zero,mul_pow,sq_eq_one_iff.mpr (figure_r₁ h0 hB)]
    field_simp
  · rw [Raw.whitening_signal C hB,Real.sq_sqrt ht.le]
  · have he := Raw.whitening_signal figure figure_whitens (h / Real.sqrt t) (Real.sqrt t)
    rw [Real.sq_sqrt ht.le] at he
    have ha : figure.a (h / Real.sqrt t) (Real.sqrt t) = h := by
      simp only [figure,Coordinates.a,sub_zero,mul_one]
      field_simp
    have hb : figure.b (h / Real.sqrt t) (Real.sqrt t) = shift h t := by
      simp only [figure,Coordinates.b,shift,sub_zero]
      field_simp
      ring
    rw [← he,ha,hb,signal_eq h ht.le]

end CLRT.Conventional
