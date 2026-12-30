module

public import CLRT.DualSequence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT

variable {Ω Θ Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
  {P : Measure Ω} [IsFiniteMeasure P] {q : Ω → Q} {D : Set Ω} {φ : Test Ω} {α : ℝ}

/-- `eq:swap`. The two amounts of rejection probability moved, written
as densities relative to P. In box coordinates they are l₀ 1_E / f.
The moment constraint expresses equality of the weighted q marginals. -/
structure Swap (P : Measure Ω) (q : Ω → Q) (D : Set Ω) (φ : Test Ω) where
  add : Test Ω
  remove : Test Ω
  room : ∀ x, add.reject x ≤ 1 - φ.reject x
  available : ∀ x, remove.reject x ≤ φ.reject x
  fixed : ∀ x ∈ D, add.reject x = 0 ∧ remove.reject x = 0
  balance : ∀ s : Set Q, MeasurableSet s →
    (∫ x in q ⁻¹' s, add.reject x ∂P) = ∫ x in q ⁻¹' s, remove.reject x ∂P

namespace Swap

variable (S : Swap P q D φ)

omit [IsFiniteMeasure P] in
def changed : Test Ω where
  reject x := φ.reject x + S.add.reject x - S.remove.reject x
  measurable := (φ.measurable.add S.add.measurable).sub S.remove.measurable
  bounds x := by
    constructor
    · linarith only [S.available x, (S.add.bounds x).1]
    · linarith only [S.room x, (S.remove.bounds x).1]

theorem feasible (hφ : φ.reject ∈ calibratedTests P q α D φ.reject) :
    S.changed.reject ∈ calibratedTests P q α D φ.reject := by
  refine ⟨S.changed.measurable, S.changed.bounds, ?_, ?_⟩
  · intro x hx
    simp [changed, (S.fixed x hx).1, (S.fixed x hx).2]
  · intro s hs
    have hi : Integrable (fun x => φ.reject x + S.add.reject x) (P.restrict (q ⁻¹' s)) :=
      (φ.integrable _).add (S.add.integrable _)
    simp only [changed]
    rw [integral_sub hi (S.remove.integrable _), integral_add (φ.integrable _)
      (S.add.integrable _), S.balance s hs, add_sub_cancel_right, hφ.2.2.2 s hs]

/-- `eq:swap`. The gain against W is exactly the change in the two integrals. -/
theorem value (W : Lp ℝ 1 P) :
    (∫ x, (S.changed.reject x - φ.reject x) * W x ∂P) =
      (∫ x, S.add.reject x * W x ∂P) - ∫ x, S.remove.reject x * W x ∂P := by
  have hi := (Lp.memLp W).integrable le_rfl
  rw [← integral_sub (S.add.mul_integrable hi) (S.remove.mul_integrable hi)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [changed]
  ring

/-- `eq:swap`. The numerator of the two-box comparison is bounded above
by the actual objective H over the class with pointwise agreement. -/
theorem upper (hφ : φ.reject ∈ calibratedTests P q α D φ.reject)
    (B : Θ → Lp ℝ 1 P) (ρ : FinitePrior Θ) :
    let W : Lp ℝ 1 P := ∑ i, ρ.weight i • B i
    (∫ x, S.add.reject x * W x ∂P) - (∫ x, S.remove.reject x * W x ∂P) ≤
      momentObjective P (calibratedTests P q α D φ.reject) φ.reject B ρ := by
  intro W
  rw [← S.value W]
  obtain ⟨_, hu⟩ := objective_bounds_aux hφ W
  exact le_csSup ⟨‖W‖, hu⟩ ⟨S.changed.reject, S.feasible hφ, rfl⟩

/-- `eq:swap`. Uniform box averages have common mass m = l₀ V₀ when
the perturbations are obtained from a common density lower bound. -/
theorem average_upper (hφ : φ.reject ∈ calibratedTests P q α D φ.reject)
    (B : Θ → Lp ℝ 1 P) (ρ : FinitePrior Θ) {m : ℝ} (hm : 0 < m) :
    let W : Lp ℝ 1 P := ∑ i, ρ.weight i • B i
    (∫ x, S.add.reject x * W x ∂P) / m - (∫ x, S.remove.reject x * W x ∂P) / m ≤
      momentObjective P (calibratedTests P q α D φ.reject) φ.reject B ρ / m := by
  intro W
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (S.upper hφ B ρ) hm.le

end Swap

/-- `sec:escape`. A vanishing sequence forces the limiting normalized
gain of any feasible sequence of swaps to be nonpositive. -/
theorem limit_swaps_nonpositive (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (ξ τ : ℝ) (ρ : ℕ → FinitePrior Alt)
    (hρ : Tendsto (fun j => dualRatio n hα ξ τ (ρ j)) atTop (𝓝 0))
    (S : ℕ → Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα))
    {L : ℝ}
    (hlim : Tendsto (fun j =>
      let W : Lp ℝ 1 (centralData (n+2)) :=
        ∑ i, (ρ j).weight i • (kernel_conditions (0 : Fin (n+2))).weights i
      ((∫ p, (S j).add.reject p * W p ∂centralData (n+2)) -
        (∫ p, (S j).remove.reject p * W p ∂centralData (n+2))) /
        tiltNormalizer (fun i => Real.exp (τ * (i.a ^ 2 + i.b ^ 2) / 2)) (ρ j))
      atTop (𝓝 L)) : L ≤ 0 := by
  refine le_of_tendsto_of_tendsto hlim hρ (Eventually.of_forall fun j => ?_)
  have hf := calibrated_of_condSimilar (known_clrt_condSimilar n hα) (agreement ξ)
  have hn : 0 ≤ tiltNormalizer (fun i => Real.exp (τ * (i.a ^ 2 + i.b ^ 2) / 2)) (ρ j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((ρ j).nonneg i) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right ((S j).upper hf
    (kernel_conditions (0 : Fin (n+2))).weights (ρ j)) hn

end CLRT
