module

public import CLRT.CHJOptimal
public import CLRT.CHJScoreWAP
public import CLRT.FirstRelative

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace CLRT.CHJ

variable {k n : ℕ} {α δ R ξ ε : ℝ}

/-- `sec:chjproof`. Optimality and uniqueness up to common null sets
among all similar tests, with neither invariance nor symmetry imposed. -/
theorem maximization (j : Fin k) (δ : ℝ) (hR : 0 < R)
    (ha : Atomless (logScore (k := k) δ R)) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns k)) (hs : CondSimilar α ψ) :
    let φ := rule (logScore δ R) (logScore_measurable k δ R) ha hα
    WAP δ ψ R ≤ WAP δ φ R ∧
      (WAP δ ψ R = WAP δ φ R ↔ ψ.reject =ᵐ[columnsLaw 0 0] φ.reject) := by
  intro φ
  have hh := score_optimal j δ hR ha hα (score_integrable j δ R) ψ hs
  rw [wap_eq j,wap_eq j δ R φ,mul_le_mul_iff_right₀ (Real.exp_pos _),
    mul_right_inj' (Real.exp_pos _).ne']
  exact hh


/-- Pointwise power reversal in `sec:infinity`. The critical radius
may depend on the alternative, which stays fixed as the weights move. -/
theorem eventual_power (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ ε)
    (φ : ℝ → Test (Columns (n+2))) (a b : ℝ) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (ha : a ≠ 0)
    (hl : Tendsto (fun R => ∫ y, |(φ R).reject y - (asTest (knownRule n hα) (n+2)).reject y|
      ∂columnsLaw (a • u) (b • u)) atTop (𝓝 0)) :
    ∀ᶠ R in atTop, (∫ y, (φ R).reject y ∂columnsLaw (a • u) (b • u)) <
      meanPower ψ a b u := by
  let P := columnsLaw (a • u) (b • u)
  let χ := asTest (knownRule n hα) (n+2)
  have hg := hψ.gain a b u hu ha
  filter_upwards [hl.eventually (gt_mem_nhds (gainFloor_pos hψ.positive ha b))] with R hr
  have h₀ := integral_mono (((φ R).integrable P).sub (χ.integrable P))
    (((φ R).integrable P).sub (χ.integrable P)).abs fun y => le_abs_self _
  rw [integral_sub' ((φ R).integrable P) (χ.integrable P)] at h₀
  have h₁ : (∫ y, (φ R).reject y ∂P) - meanPower (knownRule n hα) a b u <
      meanPower ψ a b u - meanPower (knownRule n hα) a b u :=
    lt_of_le_of_lt h₀ (lt_of_lt_of_le hr hg)
  exact (sub_lt_sub_iff_right _).mp h₁


/-- The improving test is strictly better under every CHJ weight, even
though the two average errors have the same first-order term. -/
theorem strict_wap (δ : ℝ) (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ ε) {R : ℝ} (hR : 0 < R) :
    WAP δ (asTest (knownRule n hα) (n+2)) R < WAP δ (asTest ψ (n+2)) R := by
  have hi := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h := FirstOrder.strict_error (prior δ) (gaussianPDFReal_nonneg 0 1) hi hα hψ hR
  rw [FirstOrder.error_eq _ hi,FirstOrder.error_eq _ hi,sub_lt_sub_iff_left] at h
  exact h

/-- The two rules must be distinct under the central law whenever
their rejection probabilities differ at even one fixed alternative. -/
theorem distinct_of_power {ψ φ : Test (Columns k)} {m v : Fin k → ℝ}
    (h : (∫ y, φ.reject y ∂columnsLaw m v) < ∫ y, ψ.reject y ∂columnsLaw m v) :
    ¬ ψ.reject =ᵐ[columnsLaw 0 0] φ.reject := by
  have hac : columnsLaw m v ≪ columnsLaw 0 0 :=
    (Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)
  exact fun he => h.ne' (integral_congr_ae (hac.ae_le he))

end CLRT.CHJ
