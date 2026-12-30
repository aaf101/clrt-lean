module

public import CLRT.SwapSimultaneousMix

/-!
# One nonrandomized improvement for both logarithmic rates

Choose countably many swap parameters before observing the signal.
Purify the resulting mixture once, using the two-interval construction
to retain its entire null disagreement function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Swap

private theorem sequence_exists :
    ∃ θ : ℕ → ℝ, (∀ j, 1/4 < θ j) ∧ Tendsto θ atTop (𝓝 (1/4)) := by
  refine ⟨fun j => 1/4 + 1 / ((j:ℝ)+1),fun _ => lt_add_of_pos_right _ (by positivity),?_⟩
  have h : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [add_zero] using (h.const_div_atTop 1).const_add (1/4)

private theorem power_transfer {k : ℕ} {φ τ χ : Test Data}
    (hh : ∀ a b : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → a ≠ 0 →
      1/2 * (meanPower τ a b u - meanPower φ a b u) ≤ meanPower χ a b u - meanPower φ a b u)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin k → ℝ,
      colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
        a^2 * Real.exp (-(1/4+ε)*R^2) ≤ meanPower τ a b u - meanPower φ a b u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin k → ℝ,
      colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
        a^2 * Real.exp (-(1/4+ε)*R^2) ≤ meanPower χ a b u - meanPower φ a b u := by
  intro ε hε
  have hl : 1/4+ε/2 < 1/4+ε := by linarith
  filter_upwards [relax_rate hl (by norm_num : (0:ℝ) < 1/2),hp (ε/2) (half_pos hε)]
    with R hl' hR
  intro a b u hu ha h
  refine (mul_le_mul_of_nonneg_left hl' (sq_nonneg a)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hR a b u hu ha h) (by norm_num)).trans (hh a b u hu ha)

/-- `thm:log`, `eq:uniformsharp`, `eq:logpower`. Given the fixed-parameter
swap family, one binary improvement attains the uniform power lower
bound and the null disagreement lower bound for every tolerance. -/
theorem simultaneous (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α ≤ alphaZero)
    (h : ∀ θ : ℝ, 1/4 < θ → ∃ ψ : Test Data,
      CondSimilar α (asTest ψ (n+2)) ∧
      (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
        meanPower (knownRule n hα) a b u < meanPower ψ a b u) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        c * Real.exp (-(θ/(1+2*θ))*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) :
    ∃ χ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) χ δ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            meanPower χ a b u - meanPower (knownRule n hα) a b u) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        Real.exp (-(1/6+ε)*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
          (asTest χ (n+2)) (asTest (knownRule n hα) (n+2)) := by
  obtain ⟨τ,δ,hτ,hp⟩ := Floor.sharp_lower n hα (ξ := 0) le_rfl ht
  obtain ⟨θ,hθ,he⟩ := sequence_exists
  choose ψ hs hg hl using fun j => h (θ j) (hθ j)
  choose C hc hd using hl
  let σ := Rates.mix (family τ ψ)
  obtain ⟨χ,hb,ha,hs',hg',hd'⟩ := purify_agreement n hα σ (family_similar τ ψ hτ.size hs)
  have hh (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (hne : a ≠ 0) :=
    (family_gain τ ψ hτ hg a b u hu hne).trans (sub_le_sub (hg' a b u hu) le_rfl)
  refine ⟨χ,1/2 * δ,⟨mul_pos (by norm_num) hτ.positive,hb,agreement_columns ha,hs',?_⟩,
    power_transfer hh hp,?_⟩
  · intro a b u hu hne
    rw [gainFloor,mul_assoc (1/2:ℝ),mul_assoc (1/2:ℝ)]
    exact (mul_le_mul_of_nonneg_left (hτ.gain a b u hu hne) (by norm_num)).trans
      (hh a b u hu hne)
  · intro ε hε
    have hf : (knownRule n hα).Binary := clrt_binary (knownCritical_measurable n hα)
    filter_upwards [family_disagreement hf τ ψ θ C he hc hd ε hε] with R hR
    intro u hu
    rw [hd']
    exact hR u hu

end CLRT.Swap
