module

public import CLRT.SwapBounds
public import CLRT.SwapEqual
public import CLRT.SwapAbsorb
public import CLRT.FloorTilt
public import CLRT.RateThreshold

/-!
# Simultaneous improvement and disagreement at a fixed exchange rate

Choose the tilt before using Lemma 1. The ensuing constant fixes the
exchange width uniformly in all alternatives, including arbitrarily
small nonzero first-column means.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
namespace CLRT.Swap

/-- Appendix `sec:logproof`. An equal mixture strictly improves power
and retains at least half the disagreement from the adjacent intervals.
The conclusion also holds at the threshold in `thm:rates`. -/
theorem fixed_exchange (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α ≤ alphaZero)
    (θ : ℝ) (hθ : 1/4 < θ) :
    ∃ ψ : Test Data, CondSimilar α (asTest ψ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
        meanPower (knownRule n hα) a b u < meanPower ψ a b u) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        c * exp (-(θ/(1+2*θ))*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨K,L,η,hK,hL,hη,h⟩ := exchange_bounds n hα (show 0 < θ by linarith)
  obtain ⟨ρ,hρ,hr⟩ := absorb hK hL hθ
  have hz : 1 ≤ zStar hα ^ 2 := not_lt.mp (fun hh => ht.not_gt ((threshold_regimes hα).2.2.mpr hh))
  obtain ⟨χ,δ,hχ,hg⟩ := Floor.fixed_tilt n hα (show (0:ℝ) ≤ 0 from le_rfl)
    (zero_lt_one.trans_le hz) (FirstOrder.zStar_cdf hα) hρ.1
    (lt_min hρ.2 (by linarith [hρ.2]))
  obtain ⟨ε,hε,hb⟩ := hr δ hχ.positive η hη
  obtain ⟨hs,hl,c,hc,hd⟩ := h ε hε
  obtain ⟨ψ,htest,hp,hd'⟩ := equal_mix n hα _ χ hs hχ.size
  refine ⟨ψ,htest,?_,c/2,by positivity,?_⟩
  · intro a b u hu ha
    rw [hp]
    have h₁ := (abs_le.mp ((hl a b u hu).trans (hb a b))).1
    have h₂ := hg a b u hu ha
    have h₃ := mul_pos (mul_pos hχ.positive (sq_pos_of_ne_zero ha))
      (exp_pos (-(1-ρ)*(a^2+b^2)/2))
    linarith only [h₁,h₂,h₃]
  · filter_upwards [hd] with R hR
    intro u hu
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (hR u hu) (by norm_num)).trans (hd' _)

end CLRT.Swap

