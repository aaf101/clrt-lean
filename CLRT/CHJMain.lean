module

public import CLRT.CHJComparison
public import CLRT.CHJReversal
public import CLRT.CHJScore
public import CLRT.CHJLimit
public import CLRT.CHJConvergence
public import CLRT.Proposition

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.CHJ

variable {n : ℕ} {α ξ ε : ℝ}

-- The statement concerns positive radii. Extend the index to the real
-- line only for taking a limit along atTop.
def positiveRadius (R : ℝ) := if 0 < R then R else 1

theorem positiveRadius_pos (R : ℝ) : 0 < positiveRadius R := by
  unfold positiveRadius
  split <;> positivity

/-- The fixed-length WAP maximizer in `sec:chjproof`. At every R > 0
compare the normalized log mixture score at R to its conditional quantile. -/
def maximizer (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ R : ℝ) : Test (Columns (n+2)) :=
  rule (logScore δ (positiveRadius R)) (logScore_measurable _ _ _)
    (logScore_atomless (n+1) _ _ (positiveRadius_pos R)) hα

theorem maximizer_conditional (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ R : ℝ) :
    CondSimilar α (maximizer n hα δ R) := rule_similar _ _ _ _

private theorem max_wap (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) (ψ : Test (Columns (n+2))) (hs : CondSimilar α ψ) :
    WAP δ ψ R ≤ WAP δ (maximizer n hα δ R) R ∧
      (WAP δ ψ R = WAP δ (maximizer n hα δ R) R ↔
        ψ.reject =ᵐ[columnsLaw 0 0] (maximizer n hα δ R).reject) := by
  have hr : positiveRadius R = R := ite_eq_left hR
  have h := maximization 0 δ (positiveRadius_pos R)
    (logScore_atomless (n+1) _ _ (positiveRadius_pos R)) hα ψ hs
  change WAP δ ψ (positiveRadius R) ≤ WAP δ (maximizer n hα δ R) (positiveRadius R) ∧
      (WAP δ ψ (positiveRadius R) = WAP δ (maximizer n hα δ R) (positiveRadius R) ↔
        ψ.reject =ᵐ[columnsLaw 0 0] (maximizer n hα δ R).reject) at h
  rwa [hr] at h


/-- `sec:chjproof`. The maximizing rule is similar, and every other
similar rule with the same WAP agrees almost surely under the central
law, hence under all alternatives. -/
theorem unique_maximizer (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) (C : Coordinates) :
    let φ := maximizer n hα δ R
    let S := Similar (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) α
    S φ ∧ ∀ ψ, S ψ → WAP δ ψ R ≤ WAP δ φ R ∧
      (WAP δ ψ R = WAP δ φ R ↔ ψ.reject =ᵐ[columnsLaw 0 0] φ.reject) := by
  intro φ S
  refine ⟨?_, fun ψ hs => max_wap n hα δ hR ψ
    (condSimilar_of_similar C hs ⟨hα.1.le,hα.2.le⟩)⟩
  rintro ⟨β,w⟩ (hβ : β = C.β₀)
  subst β
  simpa [power,structuralLaw,φ] using condSimilar_null (maximizer_conditional n hα δ R) (C.r₂ • w)

private theorem index_limit {k : ℕ} (j : Fin k) (δ : ℝ) (y : Columns k) :
    Tendsto (fun R => logScore δ (positiveRadius R) y) atTop (𝓝 (limitScore y)) := by
  refine (logScore_tendsto j δ y).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp [positiveRadius,hr]

/-- Conditional quantile convergence in `sec:chjproof`. -/
theorem maximizer_cutoff_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    (t : Fin (n+2) → ℝ) :
    Tendsto (fun R => threshold (logScore δ R) α t) atTop
      (𝓝 (Real.sqrt (knownCritical n α (colSq t) + colSq t))) := by
  refine (threshold_limit n hα (fun R => logScore δ (positiveRadius R))
    (fun _ => logScore_measurable _ _ _) (fun R => logScore_atomless _ _ _ (positiveRadius_pos R))
    (index_limit 0 δ) t).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp [positiveRadius,hr]

/-- `sec:chjproof`. At each fixed pair of Gaussian means the absolute
difference between the two rejection decisions goes to zero in L¹. -/
theorem maximizer_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ) (m v : Fin (n+2) → ℝ) :
    Tendsto (fun R => ∫ p, |(maximizer n hα δ R).reject p -
      (asTest (knownRule n hα) (n+2)).reject p| ∂columnsLaw m v) atTop (𝓝 0) :=
  rule_limit n hα (fun R => logScore δ (positiveRadius R)) (fun _ => logScore_measurable _ _ _)
    (fun R => logScore_atomless _ _ _ (positiveRadius_pos R)) (index_limit 0 δ) m v


/-- `sec:infinity`. One fixed gain at one fixed alternative suffices
to distinguish the improving test from the maximizer at every large R.
The two WAP inequalities and the positive-mass reversal follow. -/
theorem rankings (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ ε) :
    let χ := asTest ψ (n+2)
    let φ := asTest (knownRule n hα) (n+2)
    let φR := maximizer n hα δ
    (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
      ∀ᶠ R in atTop, (∫ p, (φR R).reject p ∂columnsLaw (a • u) (b • u)) <
        meanPower ψ a b u) ∧
    (∀ᶠ R : ℝ in atTop, WAP δ φ R < WAP δ χ R ∧ WAP δ χ R < WAP δ (φR R) R ∧
      0 < mix (n+2) {p | p.1 ≠ 0 ∧ colSq p.2 = 1 ∧
        pointPower δ R χ p < pointPower δ R (φR R) p}) ∧
    Tendsto (fun R => R * (WAP δ (φR R) R - WAP δ φ R)) atTop (𝓝 0) := by
  intro χ φ φR
  have hfixed := fun a b u hu ha =>
    eventual_power hα hψ φR a b u hu ha (maximizer_limit n hα δ _ _)
  refine ⟨hfixed,?_,?_⟩
  · obtain ⟨u,hu⟩ := (directions_unit (0 : Fin (n+2))).exists
    filter_upwards [eventually_gt_atTop (0:ℝ),hfixed 1 0 u hu one_ne_zero] with R hR hlt
    have hd : ¬ χ.reject =ᵐ[columnsLaw 0 0] (φR R).reject :=
      distinct_of_power (m := (1:ℝ) • u) (v := (0:ℝ) • u) hlt
    obtain ⟨h₁,h₂⟩ := max_wap n hα δ hR χ hψ.size
    have hstrict := lt_of_le_of_ne h₁ (mt h₂.mp hd)
    exact ⟨strict_wap δ hα hψ hR,hstrict,positive_reversal_identified 0 δ R _ _ hstrict⟩
  · refine outer_gap n hα δ φR (Eventually.of_forall fun R m =>
      (condSimilar_null (maximizer_conditional n hα δ R) m).le) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (max_wap n hα δ hR φ (known_clrt_condSimilar n hα)).1

end CLRT.CHJ
