module

public import CLRT.Anderson
public import CLRT.ExtendedTV
public import CLRT.FloorTilt
public import CLRT.InversionRaw
public import CLRT.KnownConsequences
public import CLRT.PlugEstimatorLink
public import CLRT.Proposition
public import CLRT.ScalarUnbiased

/-!
# Results of the main article

The classification uses `k = n + 1`, the construction `k = n + 2`.
In the known-covariance experiment `l` counts residual rows and may be zero.
The plug-in experiment requires `m ≥ 2`. Article Theorem 2 corresponds to
working-paper Theorem 4. The existing working-paper declarations keep their names.
-/

@[expose] public section
noncomputable section

open MeasureTheory Matrix Set Filter Topology
namespace CLRT.Submission
open Raw (columnMatrix samplingLaw onSample statistics designRoot designEquiv)
open Conditional (gaussian)
open FixedT (powerAt)

section KnownCovariance

/-- Article Theorem 1, `thm:main`. For every full-rank design, covariance and
hypothesized coefficient, the classification on the original observations
allows all measurable randomized competitors. -/
theorem theorem_one (n l : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (Ω : Raw.Cov) (hΩ : Ω.PosDef) (β₀ : ℝ)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec) :
    ∃ C : Coordinates, C.β₀ = β₀ ∧ (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 ∧
      ((¬ Admissible (samplingLaw Ω Z) (fun p => p.1 = β₀)
        (onSample C Z (levelRule hα n))) ↔ 2 ≤ n+1) :=
  Raw.theorem_one n l hα Ω hΩ β₀ Z hz

/-- Article Theorem 1, `thm:main`, in the standardized experiment `eq:experiment`. -/
theorem theorem_one_standardized (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates) :
    (¬ Admissible (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀)
      (asTest (levelRule hα n) (n+1))) ↔ 2 ≤ n+1 :=
  CLRT.classification n hα C

/-- Article Theorem 1, `thm:main`, one instrument. A distinct randomized test
with size at most α at a given b loses average power at the two opposite
shifts of S with that same b. The structural proof chooses both shifts
off the excluded line. -/
theorem theorem_one_mixture {α a : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (b : ℝ) (ψ : Test (ℝ × ℝ)) (hn : Scalar.power ψ.reject 0 b ≤ α)
    (hd : ¬ ψ.reject =ᵐ[volume] Scalar.cutoff (zStar hα)) :
    let φ := Scalar.cutoff (zStar hα)
    (Scalar.power ψ.reject a b + Scalar.power ψ.reject (-a) b) / 2 <
      (Scalar.power φ a b + Scalar.power φ (-a) b) / 2 :=
  Scalar.strict_mixture_loss ha (zStar_spec hα).1.le b ψ.measurable ψ.bounds
    (hn.trans_eq ((zStar_spec hα).2 b).symm) hd

/-- Article Theorem 1, `thm:main`, and `sec:clrt`. The benchmark has conditional
size α for every null mean of T, including with one instrument. -/
theorem theorem_one_size (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    CondSimilar α (asTest (levelRule hα n) (n+1)) := by
  cases n with
  | zero =>
    rw [one_direction_rule hα]
    have h := Oracle.oracle_size hα (1 : Fin 1 → ℝ) (by simp [colSq]) 0
    let f := fun s : Fin 1 → ℝ => (Oracle.oracle 1 (zStar hα)).reject (s,0)
    change (∫ p : Columns 1, f p.1 ∂columnsLaw 0 0) = α at h
    rw [columnsLaw, integral_fun_fst, probReal_univ, one_smul] at h
    exact fun _ => ae_of_all _ fun _ => h
  | succ n => exact known_clrt_condSimilar n hα

/-- Article Theorem 1, `thm:main`, `eq:size` and `eq:gain`. One binary rule and
positive constant work simultaneously for all means in `Improvement` and for
all designs and parameters below. The integral identity on every event in T
expresses conditional size. The power bound is unconditional. -/
theorem theorem_one_improvement (n : ℕ) {α ξ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
    ∀ (l : ℕ) (Ω : Raw.Cov), Ω.PosDef → ∀ C : Coordinates,
      (columnMatrix C)ᵀ * Ω * columnMatrix C = 1 →
      ∀ Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ, Function.Injective Z.mulVec →
      let P := samplingLaw Ω Z
      let χ := onSample C Z ψ
      let φ := onSample C Z (knownRule n hα)
      χ.Binary ∧ Dominates P (fun p => p.1 = C.β₀) χ φ ∧
      (∀ Y, let p := statistics C Z Y
            gramMinus (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ ξ →
              χ.reject Y = φ.reject Y) ∧
      (∀ π (D : Set (Fin (n+2) → ℝ)), MeasurableSet D →
        let E := (fun Y => (statistics C Z Y).2) ⁻¹' D
        (∫ Y in E, χ.reject Y ∂P (C.β₀,π)) = (P (C.β₀,π)).real E * α) ∧
      (∀ β π, β ≠ C.β₀ → π ≠ 0 →
        let r := strength (designRoot Z *ᵥ π)
        gainFloor δ (C.a β r) (C.b β r) ≤ power P χ (β,π) - power P φ (β,π)) :=
  Raw.improvement_on_sample n hα hξ

/-- Article Theorem 1, `thm:main`. Every rule on the three statistics, including
the witness above, has both sign symmetries and simultaneous rotation invariance. -/
theorem theorem_one_invariance {k : ℕ} (ψ : Test Data) (S T : Fin k → ℝ)
    (H : Vec k ≃ₗᵢ[ℝ] Vec k) :
    let χ := asTest ψ k
    (χ.reject (-S,T) = χ.reject (S,T) ∧ χ.reject (S,-T) = χ.reject (S,T)) ∧
      χ.reject (rotate H S, rotate H T) = χ.reject (S,T) :=
  ⟨separate_signs ψ S T, simultaneous_rotation ψ S T (rotate H) (rotate_dot H)⟩

/-- Article Theorem 1, `thm:main`. The gain vanishes at a zero first
stage, and tends to zero as the transformed first stage vanishes at fixed β. -/
theorem theorem_one_zero (n : ℕ) {α ξ δ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test Data}
    (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ δ) (C : Coordinates) (β : ℝ) :
    let P := structuralLaw C (n+2)
    let g := fun v => power P (asTest ψ (n+2)) (β,v) -
      power P (asTest (knownRule n hα) (n+2)) (β,v)
    g 0 = 0 ∧ Tendsto g (𝓝 0) (𝓝 0) := by
  intro P g
  have he : g 0 = 0 := by
    simp only [g, P, power, structuralLaw, smul_zero]
    exact sub_eq_zero.mpr ((condSimilar_null hψ.size 0).trans
      (condSimilar_null (known_clrt_condSimilar n hα) 0).symm)
  have hg : Continuous g :=
    ((Extended.continuous_structural_power C (asTest ψ (n+2))).sub
      (Extended.continuous_structural_power C (asTest (knownRule n hα) (n+2)))).comp
        (continuous_const.prodMk continuous_id)
  exact ⟨he, he ▸ hg.tendsto 0⟩

/-- Article Theorem 1, `thm:main`, paired alternatives in `sec:main`.
For any two unit directions and any shifts with matching absolute values,
each test has equal power across the pair. The improvement is strict at
both points whenever the first mean is nonzero. -/
theorem paired_alternatives {k : ℕ} {α ξ δ a b a' b' : ℝ} {φ ψ : Test Data}
    (hψ : Improvement k α ξ φ ψ δ) {u v : Fin k → ℝ} (hu : colSq u = 1) (hv : colSq v = 1)
    (ha : |a| = |a'|) (hb : |b| = |b'|) :
    meanPower ψ a b u = meanPower ψ a' b' v ∧
    meanPower φ a b u = meanPower φ a' b' v ∧
    (a ≠ 0 → meanPower φ a b u < meanPower ψ a b u ∧
      meanPower φ a' b' v < meanPower ψ a' b' v) := by
  have he (χ : Test Data) : meanPower χ a b u = meanPower χ a' b' v := by
    rw [← meanPower_abs χ a b hu, ← meanPower_abs χ a' b' hv, ha, hb]
    exact meanPower_independent χ _ _ hu hv
  refine ⟨he ψ, he φ, fun hne => ?_⟩
  have hg := sub_pos.mp ((gainFloor_pos hψ.positive hne b).trans_le (hψ.gain a b u hu hne))
  exact ⟨hg, (he φ).symm.trans_lt (hg.trans_eq (he ψ))⟩

/-- Article Theorem 1, `thm:main`, and Appendix A, `sec:Fproperties`.
At positive signal length every fixed cutoff on the averaged likelihood
ratio disagrees with the CLRT with positive probability. -/
theorem bayes_disagreement {n : ℕ} {α R t : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (j : Fin (n+2))
    (hR : 0 < R) {ψ : Test (Columns (n+2))} (hψ : Anderson.OddsRule j R t ψ)
    (m v : Fin (n+2) → ℝ) :
    0 < columnsLaw m v {y | ψ.reject y ≠ (asTest (knownRule n hα) (n+2)).reject y} :=
  Anderson.disagreement hα j hR hψ m v

/-- Article Corollary 1, `cor:small`. Choose the test before taking the
supremum of disagreement probabilities over all standardized means. -/
theorem corollary_one (n : ℕ) {α ε : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ∃ ψ : Test Data, ∃ δ : ℝ,
      Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      sSup {p : ℝ | ∃ (a b : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 ∧
        (columnsLaw (a • u) (b • u)).real
          {x | (asTest ψ (n+2)).reject x ≠ (asTest (knownRule n hα) (n+2)).reject x} = p} < ε :=
  CLRT.small_disagreement n hα hε

/-- Article Corollary 2, `cor:inversion`. On the original sample, coverage
and expected lengths include the zero first stage and the whole real line.
The circular bound uses the same rule and gain constant. -/
theorem corollary_two (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      (∀ (l : ℕ) (C : Coordinates) (Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ),
        Function.Injective Z.mulVec → ∀ (β : ℝ) (p : Fin (n+2) → ℝ),
          Inversion.RawConclusions C Z α (knownRule n hα) ψ β p) ∧
      Inversion.CircularConclusions (n+2) α δ (knownRule n hα) ψ :=
  Inversion.corollary_two_raw n hα ξ hξ

/-- Article Proposition 1, `prop:conditional`, and `sec:conditional`.
Continuity and completeness force conditional size α for every weak
risk improvement, including an arbitrary randomized dominator. -/
theorem proposition_one_size (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (ψ : Test (Columns (n+1)))
    (hw : WeaklyImproves (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀) ψ
      (asTest (levelRule hα n) (n+1))) :
    CondSimilar α ψ :=
  condSimilar_of_similar C (similar_of_weak_improvement C (theorem_one_size n hα) hw)
    ⟨hα.1.le,hα.2.le⟩

/-- Article Proposition 1, `prop:conditional`. A weak improvement at fixed T
has identical power at all means of S. This also holds at T = 0. -/
theorem proposition_one_fixed (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (t : Fin (n+1) → ℝ) (ψ : Test (Columns (n+1))) :
    let φ := asTest (levelRule hα n) (n+1)
    conditionalRejection ψ t ≤ conditionalRejection φ t →
    (∀ m, m ≠ 0 → powerAt φ t m ≤ powerAt ψ t m) →
    ∀ m, powerAt ψ t m = powerAt φ t m :=
  CLRT.conditional_admissibility n hα t ψ

/-- Article Proposition 1, `prop:conditional`. For each false coefficient and
each positive upper bound, one nonzero transformed first stage gives a loss
on a set of positive probability for the corresponding marginal law of T. -/
theorem proposition_one_loss (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (ψ : Test (Columns (n+1))) {β η : ℝ}
    (hβ : β ≠ C.β₀) (hη : 0 < η) :
    let φ := asTest (levelRule hα n) (n+1)
    Dominates (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀) ψ φ →
    ∃ v : Fin (n+1) → ℝ, 0 < strength v ∧ strength v < η ∧
      0 < gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v)
        {t | powerAt ψ t ((C.r₁ * (β - C.β₀)) • v) <
          powerAt φ t ((C.r₁ * (β - C.β₀)) • v)} :=
  CLRT.conditional_loss n hα C ψ hβ hη

/-- Article Proposition 1, `prop:conditional` and `eq:experiment`. For every
test on Y, integrating the reduced conditional power on any measurable set
of T gives the original joint rejection probability on that event. -/
theorem proposition_one_power {n l : ℕ} (Ω : Raw.Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec)
    (H : Vec ((n+1)+l) ≃ₗᵢ[ℝ] Vec ((n+1)+l))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (ψ : Test (Columns ((n+1)+l))) (β : ℝ) (π : Fin (n+1) → ℝ)
    {D : Set (Fin (n+1) → ℝ)} (hD : MeasurableSet D) :
    let v := designEquiv Z hz π
    let χ := Raw.average (Raw.observe C H) (columnsLaw (k := l) 0 0) ψ
    let E := (fun Y => (statistics C Z Y).2) ⁻¹' D
    (∫ Y in E, ψ.reject Y ∂samplingLaw Ω Z (β,π)) =
      ∫ t in D, powerAt χ t ((C.r₁ * (β - C.β₀)) • v)
        ∂gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v) := by
  intro v χ E
  let S := (Prod.snd : Columns (n+1) → _) ⁻¹' D
  have hS : MeasurableSet S := measurable_snd hD
  have hE : MeasurableSet E := (measurable_snd.comp (Raw.statistics_measurable C Z)) hD
  have he : E = (Prod.fst ∘ Raw.observe C H) ⁻¹' S := by
    ext Y
    exact iff_of_eq (congrArg (fun x => x ∈ S) (PlugRaw.statistics_eq Z hz H hH Y C))
  have hr := Raw.reduction C Z (designEquiv Z hz) H hH
  rw [Raw.samplingLaw_eq Ω hΩ C hc Z, ← integral_indicator hE, he,
    hr.rejection_on ψ (β,π) S hS, structuralLaw, columnsLaw,
    integral_prod_symm _ ((χ.integrable _).indicator hS), ← integral_indicator hD]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ D <;> simp [S, Set.indicator, ht, powerAt, χ, v]

/-- Article Proposition 1, `prop:conditional`, on the original observations.
A single row frame works for all competitors, including rules using all
residuals. By `proposition_one_power`, the conditional power below is a
version for the original test. -/
theorem proposition_one_on_sample (n l : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (Ω : Raw.Cov) (hΩ : Ω.PosDef) (C : Coordinates)
    (hc : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ) (hz : Function.Injective Z.mulVec) :
    ∃ H : Vec ((n+1)+l) ≃ₗᵢ[ℝ] Vec ((n+1)+l),
      (∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0) ∧
      ∀ ψ : Test (Columns ((n+1)+l)),
      Dominates (samplingLaw Ω Z) (fun p => p.1 = C.β₀) ψ (onSample C Z (levelRule hα n)) →
      ∀ β η : ℝ, β ≠ C.β₀ → 0 < η → ∃ π : Fin (n+1) → ℝ,
        let v := designEquiv Z hz π
        let χ := Raw.average (Raw.observe C H) (columnsLaw (k := l) 0 0) ψ
        let φ := asTest (levelRule hα n) (n+1)
        0 < strength v ∧ strength v < η ∧
        0 < gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v)
          {t | powerAt χ t ((C.r₁ * (β - C.β₀)) • v) <
            powerAt φ t ((C.r₁ * (β - C.β₀)) • v)} := by
  obtain ⟨H,hH⟩ := Raw.row_rotation Z hz
  refine ⟨H,hH,?_⟩
  intro ψ hd β η hβ hη
  let e := Raw.observe C H
  let φ := asTest (levelRule hα n) (n+1)
  let χ := Raw.average e (columnsLaw (k := l) 0 0) ψ
  let null := fun p : ℝ × (Fin (n+1) → ℝ) => p.1 = C.β₀
  have hr := Raw.reduction C Z (designEquiv Z hz) H hH
  have he : onSample C Z (levelRule hα n) = Raw.lift e φ := by
    apply (Test.mk.injEq _ _ _ _ _ _).mpr
    exact funext fun Y => congrArg φ.reject (PlugRaw.statistics_eq Z hz H hH Y C)
  rw [Raw.samplingLaw_eq Ω hΩ C hc Z, he] at hd
  obtain ⟨hw,p,hp⟩ := hd
  have hχ : Dominates (structuralLaw C (n+1)) null χ φ := by
    refine ⟨?_,(p.1,designEquiv Z hz p.2),?_⟩
    · intro q
      obtain ⟨y,rfl⟩ := hr.onto q
      exact (hr.risk_average null ψ y).le.trans ((hw y).trans (hr.risk_lift null φ y).le)
    · exact (hr.risk_average null ψ p).trans_lt (hp.trans_eq (hr.risk_lift null φ p))
  obtain ⟨v,hv⟩ := proposition_one_loss n hα C χ hβ hη hχ
  refine ⟨(designEquiv Z hz).symm v,?_⟩
  simpa only [LinearEquiv.apply_symm_apply] using hv

/-- Article Corollary 3, `cor:infinity`. One distinct test works for every
probability measure on signals. Strictness is equivalent to positive mass
on identified alternatives. The last bound applies to each fixed radius. -/
theorem corollary_three (n : ℕ) {α ξ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      let φ := asTest (knownRule n hα) (n+2)
      let χ := asTest ψ (n+2)
      (0 < ∫ p, φ.reject p * (1 - χ.reject p) ∂columnsLaw 0 0) ∧
      ∀ W : Measure (Signal (n+2)), IsProbabilityMeasure W →
        wap W signalLaw φ ≤ wap W signalLaw χ ∧
        (wap W signalLaw φ < wap W signalLaw χ ↔ 0 < W {θ | θ.1 ≠ 0}) ∧
        ∀ R : ℝ, (∀ᵐ θ ∂W, θ.1 ^ 2 + θ.2.1 ^ 2 = R ^ 2) → 0 < W {θ | θ.1 ≠ 0} →
          0 < δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ∧
          δ * Real.exp (-(R ^ 2) / 2) * (∫ θ, θ.1 ^ 2 ∂W) ≤
            wap W signalLaw χ - wap W signalLaw φ :=
  CLRT.failure_at_infinity n hα hξ

/-- Article Lemma 1, `lem:positive` and `eq:objective`. At every admissible
tilt, the positive bound is uniform in the finite prior and its support. -/
theorem lemma_one (n : ℕ) {α ξ c τ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hu : τ < min (1/2) (c/2)) :
    0 < ⨅ μ : FinitePrior Alt, dualRatio n hα ξ τ μ :=
  CLRT.lemma_one n hα hξ hc he hτ hu

/-- Article Theorem 1 from Lemma 1, `thm:main`, `lem:positive` and `eq:floor`.
Retaining the tilt gives the stronger simultaneous bound used in the supplement. -/
theorem fixed_tilt (n : ℕ) {α ξ c τ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (hτ : 0 < τ) (hu : τ < min (1/2) (c/2)) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 →
        δ * a^2 * Real.exp (-(1-τ)*(a^2+b^2)/2) ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u :=
  Floor.fixed_tilt n hα hξ hc he hτ hu

/-- Article Lemma 2, `lem:exact`. A nonzero measure on the closed quadrant
with a Gaussian exponential moment has nonzero transform somewhere on every
nonempty open interval of positive q. -/
theorem lemma_two (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (μ : Measure Scale.Quadrant) (hμ : μ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hm : (∫⁻ x, ENNReal.ofReal (Real.exp (ε*((x.1:ℝ)^2+(x.2:ℝ)^2))) ∂μ) < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q ∈ Ioo a b, TzeroMeasure n μ (knownCritical n α q) (q + knownCritical n α q) ≠ 0 :=
  CLRT.exact_nonvanishing n hα μ hμ hε hm ha hab

end KnownCovariance

section EstimatedCovariance

open PlugRaw (law rawRule rawSize rawSizeCurve Comparison)
variable {n m : ℕ} {α γ : ℝ}

/-- Article Theorem 2, `thm:estimated`. For every full-rank design there
is a single row frame that works at every nominal index. -/
theorem theorem_two_on_sample (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ) (hm : 2 ≤ m) :
    ∃ H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m),
      (∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0) ∧
      ∀ γ : ℝ, ∀ hγ : γ ∈ Ioo (0:ℝ) 1,
      ((¬ Admissible (law Z) (fun p => p.1 = β₀) (rawRule (n:=n) (m:=m) β₀ H hγ)) ↔
        2 ≤ n+1) :=
  PlugRaw.on_sample Z hz β₀ hm

section Frame

variable (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m)
include hH hm

/-- Article Theorem 2, `thm:estimated`. At each nominal index the plug-in
CLRT is inadmissible among all randomized full-sample rules exactly for
two or more instruments. -/
theorem theorem_two (hγ : γ ∈ Ioo (0:ℝ) 1) :
    (¬ Admissible (law Z) (fun p => p.1 = β₀) (rawRule (n:=n) (m:=m) β₀ H hγ)) ↔
      2 ≤ n+1 :=
  PlugRaw.theorem_four Z hz β₀ H hH hm hγ

/-- Article Theorem 2, `thm:estimated` and `sec:plugin`. Almost surely at
every parameter, the rule uses the unrestricted residual covariance
`Yᵀ(I−P_Z)Y/m` at every nominal index and for either choice of column signs. -/
theorem theorem_two_estimator (p : PlugRaw.Param (n+1)) :
    ∀ᵐ Y ∂law Z p, (PlugRaw.estimate Z Y).PosDef ∧
    ∀ C : Coordinates, C.β₀ = β₀ →
      (columnMatrix C)ᵀ * PlugRaw.estimate Z Y * columnMatrix C = 1 →
    ∀ γ : ℝ, ∀ hγ : γ ∈ Ioo (0:ℝ) 1,
      (rawRule (n:=n) (m:=m) β₀ H hγ).reject Y =
        (onSample C Z (levelRule hγ n)).reject Y :=
  PlugRaw.estimator_agreement Z hz β₀ H hH hm p

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`. At each
fixed covariance the strong-first-stage null limit exceeds the nominal
index, with no restriction on how the first-stage direction varies. -/
theorem plugin_limit (hγ : γ ∈ Ioo (0:ℝ) 1) (Ω : PlugRaw.Cov)
    {ι : Type*} {l : Filter ι} {v : ι → Fin (n+1) → ℝ}
    (hv : Tendsto (fun i => PlugRaw.stage Z (v i)) l atTop) :
    Tendsto (fun i => power (law Z) (rawRule β₀ H hγ) (β₀,v i,Ω)) l
      (𝓝 (PlugSize.Ftail 1 m (zStar hγ ^ 2))) ∧
    γ < PlugSize.Ftail 1 m (zStar hγ ^ 2) :=
  ⟨PlugRaw.raw_limit Z hz β₀ H hH hm hγ Ω hv, PlugSize.Ftail_strict (by omega) hγ⟩

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`. No level-α
test weakly improves on the plug-in test at the uncorrected index α. -/
theorem plugin_no_level_improvement (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test (Columns ((n+1)+m))}
    (hl : Level (law Z) (fun p => p.1 = β₀) α ψ) :
    ¬ WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ (rawRule β₀ H hα) :=
  PlugRaw.no_level_improvement Z hz β₀ H hH hm hα hl

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`. The
supremum over first stages and positive-definite covariances depends
only on the dimensions and the nominal index. -/
theorem plugin_size_curve :
    rawSizeCurve Z β₀ H = PlugSize.size n m ∧
    ContinuousOn (rawSizeCurve Z β₀ H) (Ioo 0 1) ∧
    StrictMonoOn (rawSizeCurve Z β₀ H) (Ioo 0 1) ∧
    Tendsto (rawSizeCurve Z β₀ H) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  ⟨PlugRaw.rawSizeCurve_eq Z hz β₀ H hH hm,
    PlugRaw.rawSizeCurve_continuous Z hz β₀ H hH hm,
    PlugRaw.rawSizeCurve_strictMono Z hz β₀ H hH hm,
    PlugRaw.rawSizeCurve_zero Z hz β₀ H hH hm⟩

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`. The index
giving exact supremum size α is unique below α for every positive k. -/
theorem plugin_recalibration (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃! γ, γ ∈ Ioo (0:ℝ) α ∧ rawSizeCurve Z β₀ H γ = α :=
  PlugRaw.raw_recalibration Z hz β₀ H hH hm hα

end Frame

/-- Article Theorem 2, `thm:estimated`. `Comparison` quantifies over all
coefficients, first stages and positive-definite covariances after the
single binary test is chosen. Every null and every zero first stage ties,
and every identified alternative improves strictly. -/
theorem theorem_two_improvement (Z : Matrix (Fin ((n+2)+m)) (Fin (n+2)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+2)+m) ≃ₗᵢ[ℝ] Vec ((n+2)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ ψ : Test (Columns ((n+2)+m)),
      Comparison Z β₀ ψ (rawRule (n:=n+1) (m:=m) β₀ H hγ) :=
  PlugRaw.improvement Z hz β₀ H hH hm hγ

/-- Article Theorem 2, `thm:estimated`. Every weak improvement must
preserve all null probabilities and tie at every zero first stage. -/
theorem theorem_two_ties {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) (β₀ : ℝ)
    {ψ φ : Test (Columns N)} (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ φ) :
    (∀ v Ω, power (law Z) ψ (β₀,v,Ω) = power (law Z) φ (β₀,v,Ω)) ∧
    (∀ β Ω, power (law Z) ψ (β,0,Ω) = power (law Z) φ (β,0,Ω)) :=
  ⟨PlugRaw.weak_ties Z β₀ hw, PlugRaw.weak_zero Z β₀ hw⟩

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`, one
instrument. The recalibrated cutoff is the unique nonnegative cutoff
with Fisher–Snedecor upper tail α. -/
theorem plugin_recalibration_single (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1)
    (hs : PlugSize.size 0 m γ = α) :
    ∀ c : ℝ, 0 ≤ c → (PlugSize.Ftail 1 m c = α ↔ c = zStar hγ ^ 2) := by
  have he := (PlugSize.size_one m hγ).symm.trans hs
  have hmono : StrictAntiOn (PlugSize.Ftail 1 m) (Ici 0) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    exact PlugSize.Ftail_strictAnti 0 r
  exact fun c hc => ⟨fun h => hmono.injOn hc (sq_nonneg _) (h.trans he.symm),
    fun h => h.symm ▸ he⟩

/-- Article Theorem 2, `thm:estimated`, and `sec:recalibration`, two or more
instruments. The common nominal index precedes the design. The competitor
matches the recalibrated rule at each null and both have exact size α. -/
theorem recalibrated_improvement (n : ℕ) (hm : 2 ≤ m) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ γ ∈ Ioo (0:ℝ) α, ∃ hγ : γ ∈ Ioo (0:ℝ) 1,
      (∀ γ' ∈ Ioo (0:ℝ) 1, PlugSize.size (n+1) m γ' = α → γ' = γ) ∧
      ∀ (Z : Matrix (Fin ((n+2)+m)) (Fin (n+2)) ℝ) (hz : Function.Injective Z.mulVec)
        (β₀ : ℝ) (H : Vec ((n+2)+m) ≃ₗᵢ[ℝ] Vec ((n+2)+m)),
      (∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0) →
      let φ := rawRule (n:=n+1) (m:=m) β₀ H hγ
      ∃ ψ : Test (Columns ((n+2)+m)), Comparison Z β₀ ψ φ ∧
        Dominates (law Z) (fun p => p.1 = β₀) ψ φ ∧
        rawSize Z β₀ φ = α ∧ rawSize Z β₀ ψ = α :=
  PlugRaw.recalibrated_improvement n hm hα

end EstimatedCovariance

end CLRT.Submission
