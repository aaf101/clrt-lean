module

public import CLRT.SwapSimultaneousReset
public import CLRT.FloorAverage

/-!
# A fixed mixture for both lower bounds

The zero component has weight one half. The remaining geometric weights
are distributed across the swap family. Each contribution to power or
disagreement survives with its fixed weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Swap

variable {k n : ℕ} {α : ℝ} {φ : Test Data}

/-- `eq:uniformsharp`, `eq:logpower`. The first rule supplies the power
bound and the remaining rules supply the disagreement bound. -/
def family (τ : Test Data) (ψ : ℕ → Test Data) : ℕ → Test Data
  | 0 => τ
  | j+1 => ψ j

/-- The common conditional size survives the mixture in `thm:log`. -/
theorem family_similar (τ : Test Data) (ψ : ℕ → Test Data)
    (ht : CondSimilar α (asTest τ (n+2))) (hs : ∀ j, CondSimilar α (asTest (ψ j) (n+2))) :
    CondSimilar α (asTest (Rates.mix (family τ ψ)) (n+2)) := by
  let χ := Rates.mix (family τ ψ)
  apply calibrated_condSimilar (Nat.succ_pos _) _ (D := ∅) (φ := χ.reject)
  refine ⟨χ.measurable,χ.bounds,eqOn_empty _ _,fun s hs' => Rates.mix_size _ _ _ ?_⟩
  rintro (_|j)
  · exact (calibrated_of_condSimilar ht ∅).2.2.2 s hs'
  · exact (calibrated_of_condSimilar (hs j) ∅).2.2.2 s hs'

/-- `eq:uniformsharp`. The power gain of the first rule survives with
weight one half when every additional rule strictly improves power. -/
theorem family_gain (τ : Test Data) (ψ : ℕ → Test Data) {δ : ℝ}
    (ht : Improvement k α 0 φ τ δ)
    (hg : ∀ j, ∀ a b : ℝ, ∀ u : Fin k → ℝ, colSq u = 1 → a ≠ 0 →
      meanPower φ a b u < meanPower (ψ j) a b u)
    (a b : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1) (ha : a ≠ 0) :
    1/2 * (meanPower τ a b u - meanPower φ a b u) ≤
      meanPower (Rates.mix (family τ ψ)) a b u - meanPower φ a b u := by
  let μ := columnsLaw (a • u) (b • u)
  let σ := fun j => asTest (family τ ψ j) k
  have hn : ∀ j, 0 ≤ Rates.gain μ (σ j) (asTest φ k) := by
    rintro (_|j)
    · exact (mul_nonneg (mul_nonneg ht.positive.le (sq_nonneg _)) (Real.exp_pos _).le).trans
        (ht.gain a b u hu ha)
    · exact sub_nonneg.mpr (hg j a b u hu ha).le
  rw [show (1:ℝ)/2 = Rates.weight 0 by norm_num [Rates.weight]]
  exact Rates.component_le_gain μ σ (asTest φ k) hn 0

/-- `thm:log`. Any fixed positive multiplier is absorbed by an
arbitrarily small relaxation of the exponent. -/
theorem relax_rate {c d K : ℝ} (h : d < c) (hK : 0 < K) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-c * R^2) ≤ K * Real.exp (-d * R^2) := by
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (sub_neg.mpr h))
  filter_upwards [ht.eventually (gt_mem_nhds hK)] with R hR
  rw [show -c * R^2 = (d-c)*R^2 + -d*R^2 by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hR.le (Real.exp_pos _).le

/-- `eq:logpower`. For disagreement, the first rule can be arbitrary.
The original CLRT decision is binary, so no individual contribution to
disagreement cancels in the mixture. -/
theorem family_disagreement (hb : φ.Binary) (τ : Test Data) (ψ : ℕ → Test Data)
    (θ C : ℕ → ℝ) (ht : Tendsto θ atTop (𝓝 (1/4))) (hc : ∀ j, 0 < C j)
    (hf : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ u : Fin k → ℝ, colSq u = 1 →
      C j * Real.exp (-(θ j / (1 + 2 * θ j)) * R^2) ≤
        Rates.disagreement (columnsLaw 0 (R • u)) (asTest (ψ j) k) (asTest φ k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ u : Fin k → ℝ, colSq u = 1 →
      Real.exp (-(1/6+ε)*R^2) ≤ Rates.disagreement (columnsLaw 0 (R • u))
        (asTest (Rates.mix (family τ ψ)) k) (asTest φ k) := by
  intro ε hε
  have he : Tendsto (fun j => θ j / (1 + 2 * θ j)) atTop (𝓝 (1 / 6)) := by
    have h := ht.div (tendsto_const_nhds.add (ht.const_mul 2))
      (by norm_num : (1 : ℝ) + 2 * (1 / 4) ≠ 0)
    norm_num [Pi.div_def] at h
    exact h
  obtain ⟨j,hj⟩ := (he.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))).exists
  have hw : 0 < Rates.weight (j+1) := by unfold Rates.weight; positivity
  filter_upwards [relax_rate hj (mul_pos hw (hc j)),hf j] with R hR hR'
  intro u hu
  rw [mul_assoc] at hR
  refine hR.trans ((mul_le_mul_of_nonneg_left (hR' u hu) hw.le).trans ?_)
  exact Rates.component_le_disagreement (columnsLaw 0 (R • u))
    (fun i => asTest (family τ ψ i) k) (φ := asTest φ k) (fun p => hb (statistic p)) (j+1)

end CLRT.Swap
