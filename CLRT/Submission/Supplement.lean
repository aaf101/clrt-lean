module

public import CLRT.FirstOptimal
public import CLRT.FirstPairBand
public import CLRT.CHJMain
public import CLRT.OracleConsequences
public import CLRT.RateOrder
public import CLRT.TheoremTwo
public import CLRT.RateDiscussionWeights
public import CLRT.ArcSetRelative
public import CLRT.FloorTilt
public import CLRT.LaplaceCalibration
public import CLRT.AngularEstimate
public import CLRT.AngularDensity
public import CLRT.AngularFlat
public import CLRT.Singularity
public import CLRT.TinyAngle
public import CLRT.ABCExtend
public import CLRT.ABCMoments
public import CLRT.ConventionalFigure
public import CLRT.ArcBounds
public import CLRT.ArcSetLog
public import CLRT.ArcSetFirst

/-!
# Supplemental appendix to the submission

The instrument count is `k = n + 2`. All comparisons use known covariance.
In S.1 the optimum ranges over all level tests. From S.2 onward the power
comparisons impose weak dominance at every alternative. The two sharp arc
rates in S.5 restrict the comparison further to a common rule at every candidate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace CLRT.Submission.Supplement
open FirstOrder Inversion

/-! ## S.1. First-order optimality at infinity -/

/-- Proposition S.1 (`prop:firstorder`). The CLRT and the infimum over all level tests
share the same leading constant. The infimum is taken separately at each radius.
The formula also allows the density to vanish at the null. -/
theorem proposition_s1 (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {c : ℝ} (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hcont : ContinuousAt w C.β₀) :
    Tendsto (fun R => R * (1 - fixedWAP C w (clrtLevel n hα).1 R)) atTop
      (𝓝 (2*Real.sqrt c*|C.r₂/C.r₁| * w C.β₀)) ∧
    Tendsto (fun R => R * ⨅ ψ : LevelTest (n+2) α, 1 - fixedWAP C w ψ.1 R) atTop
      (𝓝 (2*Real.sqrt c*|C.r₂/C.r₁| * w C.β₀)) :=
  FirstOrder.proposition_two n hα hc he C hw hn hi hcont

open ProbabilityTheory in
/-- Proposition S.1 (`prop:firstorder`), in the CHJ normalization for every δ. -/
theorem proposition_s1_chj (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ) :
    let C : Coordinates := ⟨0,1,1,-δ,one_ne_zero,one_ne_zero⟩
    let w := gaussianPDFReal 0 1
    Tendsto (fun R => R * averageError C w (clrtLevel n hα).1 R) atTop
      (𝓝 (2*zStar hα / Real.sqrt (2*Real.pi))) ∧
    Tendsto (fun R => R * ⨅ ψ : LevelTest (n+2) α, averageError C w ψ.1 R) atTop
      (𝓝 (2*zStar hα / Real.sqrt (2*Real.pi))) :=
  FirstOrder.chj_limit n hα δ

/-- S.1 after Proposition S.1 (`prop:firstorder`). Contribution of the fixed band
in the first shift and uniform bounds for the structural coefficients in it. -/
theorem fixed_band (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (C : Coordinates)
    {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β) (hc : ContinuousAt w C.β₀)
    {H : ℝ} (hH : 0 < H) :
    Tendsto (fun R => R * ∫ β in fixedBand C R H,
      profile (clrtLevel n hα).1 R (coefficient C β)*w β) atTop
      (𝓝 ((|C.r₂/C.r₁| * w C.β₀) * ∫ h in Icc (-H) H, miss (zStar hα) h)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ R : ℝ in atTop, ∀ β ∈ fixedBand C R H,
      |(R / axisNorm C β) / R - (1 / |C.r₂|)| < δ) ∧
    ∀ᶠ R : ℝ in atTop, ∀ β ∈ fixedBand C R H,
      |β-C.β₀| ≤ (H * (|C.r₂|+1) / |C.r₁|) / R :=
  ⟨FirstOrder.fixed_band_error n hα C hw hn hc H,
    fun _ hδ => FirstOrder.fixed_band_strength C H hδ,
    FirstOrder.fixed_band_coefficient C hH⟩

open CHJ in
/-- S.1 (`sec:firstproof`). Uniqueness of the CHJ maximizer among similar tests. -/
theorem chj_maximizer (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) (C : Coordinates) :
    let φ := maximizer n hα δ R
    let S := Similar (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) α
    S φ ∧ ∀ ψ, S ψ → WAP δ ψ R ≤ WAP δ φ R ∧
      (WAP δ ψ R = WAP δ φ R ↔ ψ.reject =ᵐ[columnsLaw 0 0] φ.reject) :=
  CHJ.unique_maximizer n hα δ hR C

open CHJ in
/-- S.1 (`sec:firstproof`). Eventual pointwise and weighted rankings, positive mass
of reversals and the scaled gap between the changing maximizer and the CLRT. -/
theorem chj_rankings (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    {ξ ε : ℝ} {ψ : Test Data}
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
    Tendsto (fun R => R * (WAP δ (φR R) R - WAP δ φ R)) atTop (𝓝 0) :=
  CHJ.rankings n hα δ hψ

/-- S.1 (`sec:firstproof`), also following article Corollary 3 (`cor:infinity`).
A single radius threshold works for any given finite family of identified alternatives. -/
theorem chj_finite (n : ℕ) {α ξ ε : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (δ : ℝ)
    {ψ : Test Data} (hψ : Improvement (n+2) α ξ (knownRule n hα) ψ ε)
    {ι : Type*} [Finite ι] (a b : ι → ℝ) (u : ι → Fin (n+2) → ℝ)
    (hu : ∀ i, colSq (u i) = 1) (ha : ∀ i, a i ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ i,
      (∫ p, (CHJ.maximizer n hα δ R).reject p ∂columnsLaw (a i • u i) (b i • u i)) <
        meanPower ψ (a i) (b i) (u i) :=
  Filter.eventually_all.mpr fun i =>
    (CHJ.rankings n hα δ hψ).1 (a i) (b i) (u i) (hu i) (ha i)

/-! ## S.2. The value of knowing the first-stage direction -/

/-- Corollary S.1 (`cor:rate`). The constants are common to all competing tests,
directions and signals of length at least one. -/
theorem corollary_s1_pointwise (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ C : Coordinates, ∀ ψ : Test (Columns (n+2)),
    let φ := (clrtLevel n hα).1
    WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ φ →
    ∀ (a b R : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 → 1 ≤ R → R^2 = a^2+b^2 →
      let P := columnsLaw (a • u) (b • u)
      let g := (∫ y, ψ.reject y ∂P) - (∫ y, φ.reject y ∂P)
      let D := 1 - miss (zStar hα) a - (∫ y, φ.reject y ∂P)
      0 ≤ g ∧ g ≤ D ∧ D ≤ K * Real.exp (-γ*a^2) / R^2 :=
  Oracle.corollary_four_pointwise n hα

/-- Corollary S.1 (`cor:rate`). The weighted bound holds uniformly over competitors. -/
theorem corollary_s1_wap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ : Test (Columns (n+2)),
      let φ := (clrtLevel n hα).1
      WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ φ →
      fixedWAP C w ψ R - fixedWAP C w φ R ∈ Icc (0:ℝ) (M/R^3) :=
  Oracle.corollary_four_wap n hα C hw hn hi hc

/-- S.2 (`sec:direction`). Limiting power at the local structural alternatives. -/
theorem local_power (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (ψ : Test (Columns (n+2)))
    (hw : WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ
      (clrtLevel n hα).1) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (h : ℝ) :
    Tendsto (fun r => power (structuralLaw C (n+2)) ψ (C.β₀ + h/r,r • u)) atTop
      (𝓝 (1 - miss (zStar hα) (C.r₁*h))) :=
  Oracle.local_power n hα C ψ hw u hu h

open ProbabilityTheory in
/-- S.2 (`sec:direction`). Leading constant for fixed a as the second shift grows
in absolute value. -/
theorem direction_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (a : ℝ) :
    Tendsto (fun b => b^2 * (1 - meanPower (knownRule n hα) a b u - miss (zStar hα) a))
      (comap (fun b : ℝ => |b|) atTop)
      (𝓝 (((n:ℝ)+1)/2 * (a * (gaussianPDFReal 0 1 (zStar hα - a) -
        gaussianPDFReal 0 1 (zStar hα + a))))) :=
  Oracle.direction_limit n hα u hu a

/-- S.2 (`sec:direction`). Leading constant for the average advantage of knowing u. -/
theorem direction_average_limit (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    Tendsto (fun R : ℝ => R^3 * ∫ β, (∫ v : Fin (n+2) → ℝ, (1 -
      miss (zStar hα) (R*(coefficient C β).1) - meanPower (knownRule n hα)
        (R*(coefficient C β).1) (R*(coefficient C β).2) v) ∂directions (n+2)) * w β) atTop
      (𝓝 (((n:ℝ)+1) * zStar hα * (|C.r₂/C.r₁| * w C.β₀))) :=
  Oracle.averaged_advantage n hα C hw hn hi hc

/-! ## S.3. Sharp bounds on power gains and disagreement -/

open Rates

/-- S.3 (`sec:rates`). Ordering of the gain suprema and the worst-direction
interpretation of the invariant supremum. -/
theorem gain_order (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (R : ℝ) :
    A C n hα w R ≤ I C n hα R ∧ I C n hα R ≤ G C n hα R ∧
      maximin C n hα R = I C n hα R :=
  ⟨Rates.A_le_I C n hα hn hi R, Rates.I_le_G C n hα R, Rates.maximin_eq_I C n hα R⟩

/-- Theorem S.1 (`thm:log`, `eq:logpower`, `eq:uniformsharp`). One binary rule
attains both lower rates. The uniform upper bound permits the competitor and
all mean parameters to vary with the radius. -/
theorem theorem_s1 (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) :
    Tendsto (fun R => Real.log (G C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (I C n hα R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (A C n hα w R) / R^2) atTop (𝓝 (-(1/4))) ∧
    Tendsto (fun R => Real.log (D C n hα R) / R^2) atTop (𝓝 (-(1/6))) ∧
    UniformUpper C n hα ∧
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      (∀ C, Rates.feasible C n hα (asTest ψ (n+2))) ∧ invariant (asTest ψ (n+2)) ∧
      (∀ S T, (asTest ψ (n+2)).reject (-S,T) = (asTest ψ (n+2)).reject (S,T) ∧
              (asTest ψ (n+2)).reject (S,-T) = (asTest ψ (n+2)).reject (S,T)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
          a^2 * Real.exp (-(1/4+ε)*R^2) ≤
            gain (columnsLaw (a • u) (b • u)) (asTest ψ (n+2)) (clrtLevel n hα).1) ∧
      ∀ u : ℝ → Fin (n+2) → ℝ, (∀ R, colSq (u R) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ (n+2)) (asTest (knownRule n hα) (n+2))) / R^2)
          atTop (𝓝 (-(1/6))) :=
  Upper.theorem_two C n hα ht hn hi

/-- S.3 following `eq:uniformsharp`. The same lower bound holds for all probability
measures on the sphere with positive mean squared first shift. -/
theorem weighted_sphere (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      feasible C n hα (asTest ψ (n+2)) ∧ invariant (asTest ψ (n+2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ W : Measure (Signal (n+2)),
        IsProbabilityMeasure W → (∀ᵐ θ ∂W, θ.1^2+θ.2.1^2 = R^2) → (0 < ∫ θ, θ.1^2 ∂W) →
        let φ := (clrtLevel n hα).1
        let g := normalizedGain W (asTest ψ (n+2)) φ
        let G := sSup {y | ∃ τ, feasible C n hα τ ∧ y = normalizedGain W τ φ}
        Real.exp (-(1/4+ε)*R^2) ≤ g ∧ g ≤ G ∧ G ≤ Real.exp (-(1/4-ε)*R^2) :=
  Rates.weighted_sphere C n hα ht

/-- S.3 following `eq:uniformsharp`. For the weights of Proposition S.1,
the second moment scales as R² and the greatest proportional reduction in
average type II error has the same logarithmic rate as the absolute gain. -/
theorem proportional_reduction (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) (hp : 0 < w C.β₀) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ R : ℝ, (∫ β, (R*(coefficient C β).1)^2*w β) = κ * R^2) ∧
    Arc.LogRate (fun R => A C n hα w R / averageError C w (clrtLevel n hα).1 R) (1/4) :=
  ⟨⟨Floor.kappa C w, Floor.kappa_pos C hn hi, Floor.coefficient_moment C w⟩,
    Arc.LogRate.relative (theorem_s1 C n hα ht hn hi).2.2.1 (by norm_num)
      (mul_pos (mul_pos (mul_pos zero_lt_two (zStar_spec hα).1)
        (abs_pos.mpr (div_ne_zero C.hr₂ C.hr₁))) hp)
      (FirstOrder.optimal n hα C hw hn hi hc).1⟩

/-- S.3 (`eq:floor`). For every tilt strictly between zero and one half,
one test with conditional size α works at every nonzero first shift. -/
theorem fixed_tilt (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ht : α < alphaZero)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α 0 (knownRule n hα) ψ δ ∧
      Floor.TiltBound (n+2) (knownRule n hα) ψ δ ρ :=
  Floor.fixed_tilt n hα le_rfl (sq_pos_of_pos (zStar_spec hα).1) (zStar_cdf hα) hρ.1
    (lt_min hρ.2 (hρ.2.trans (div_lt_div_of_pos_right ((threshold_regimes hα).1.mp ht)
      zero_lt_two)))

/-! ## S.4. Proof of the sharp bounds -/

open Laplace Metric in
/-- Lemma S.1 (`lem:cal`). A single analytic Laplace density works for all truncations. -/
theorem lemma_s1 (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    AnalyticOnNhd ℂ (C₀ n hα) (ball 0 1) ∧
    C₀ n hα 0 = (↑((n:ℝ)+1):ℂ) * ↑(zStar hα^2:ℝ) / 2 ∧
    (∀ r ∈ Ico (0:ℝ) 1, (C₀ n hα r).im = 0) ∧
    ∀ d ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
      ‖(knownCritical n α q:ℂ) - (↑(zStar hα^2:ℝ):ℂ) - LT (q/2) d (C₀ n hα)‖ ≤
        M * Real.exp (-(q/2)*d) :=
  Laplace.lemma_cal n hα

open Kummer in
/-- Lemma S.2 (`lem:angular`). Uniform finite-part angular transform and error bound. -/
theorem lemma_s2 {v ε a W T : ℝ} (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (ha : 0 < a) (S : ℝ) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 →
      -1 < s.re → s.re < 0 → a ≤ l.re →
      ‖l‖ ≤ S → ‖l*c/2‖ ≤ T → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ U : ℝ, 0 ≤ U →
      ‖angularIntegral s l c w v U - transformed s l c w v U‖ ≤
        C * Real.exp (-(v*U*l.re)/2 + C*Real.sqrt U) :=
  Kummer.lemma_angular hv he ha S hW hT

open Kummer Metric in
/-- Lemma S.2 (`lem:angular`). Absolute convergence and differentiation through the
endpoint of the integration segment. -/
theorem lemma_s2_density {v ε W : ℝ} {s l : ℂ} {w : ℕ → ℂ}
    (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hs : ‖s+1/2‖ ≤ 1) (hl : l ≠ 0) (c : ℂ)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) :
    AnalyticOnNhd ℂ (density s l c w) (closedBall 0 (v*‖l‖)) ∧
    ∀ z ∈ closedBall (0:ℂ) (v*‖l‖),
      Summable (fun n => ‖B s l c w n * z^n‖) ∧
      HasSum (fun n : ℕ => B s l c w n * n * z^(n-1)) (deriv (density s l c w) z) ∧
      Summable (fun n : ℕ => ‖B s l c w n * n * z^(n-1)‖) :=
  Kummer.density_regular hv ht hs hl c hw

open Kummer in
/-- Lemma S.2 (`lem:angular`). One geometric ratio bounds the series terms and their
first derivatives uniformly over the displayed parameter ranges. -/
theorem lemma_s2_geometric {v ε T D L : ℝ} (hv : 0 < v) (ht : v*(1+Real.exp ε) < 1)
    (hT : 0 ≤ T) (hD : 0 < D) (W : ℝ) (hL : 0 < L) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ {s l c : ℂ} {w : ℕ → ℂ}, ‖s+1/2‖ ≤ 1 → L ≤ ‖l‖ →
      ‖l^(-s)‖ ≤ D → ‖l*c/2‖ ≤ T^2 → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ z : ℂ, ‖z‖ ≤ v*‖l‖ → ∀ n : ℕ,
        ‖B s l c w n * z^n‖ ≤ K*ρ^n ∧
        ‖B s l c w n * n * z^(n-1)‖ ≤ (K/(v*L))*ρ^n :=
  Kummer.B_terms hv ht hT hD W hL

open Volterra in
/-- Lemma S.3 (`lem:flat`). Holomorphic Volterra weights and cancellation at the
moving critical value uniformly over the full boundary. -/
theorem lemma_s3 (n : ℕ) {α d v ε : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (ha : α < alphaZero)
    (L : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hε : 0 < ε) (he : v*(1+Real.exp ε)<1) :
    let c := zStar hα^2
    let ν := (n:ℝ)+1
    let F := Laplace.C₀ n hα
    ∃ V s w, Branch V s c L ∧ Solution V F s w c d ν ε ∧
      (∀ z ∈ V, d < z.re ∧ 0 < (exponent ν z).re) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
        ∀ z ∈ V, ∀ U ∈ Icc (0:ℝ) q,
          ‖boundaryWeight (s z) z (knownCritical n α q) (exponent ν z) (w z) v d q U‖ ≤
            M*Real.exp (-min (d*q) (v*U*z.re)/2 + M*Real.sqrt q) :=
  Volterra.lemma_flat n hα ha L hd hv hε he

open Singularity in
/-- Lemma S.4 (`lem:singularity`). Continuation of the sum gives convergence of
each integral in a neighborhood of the endpoint. Here `x` is the paper’s endpoint b,
`b` bounds the amplitude below, and `r` is a common disk radius. `Term.Regular`
uses the two displayed phases and the bound on |log v|, allowing v up to one.
The complex neighborhood conclusion includes a real interval to the right. -/
theorem lemma_s4 {r b M : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (hM : 0 < M) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ 0 < P₀ ∧ ∀ x ∈ Icc (1:ℝ) 2,
    ∀ {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
      (μ : ∀ i, Measure (X i)) (T : ∀ i, X i → Term) (G : ℂ → ℂ),
      (∀ i p, (T i p).Regular x r b M δ P₀) → AnalyticAt ℂ G (x:ℂ) →
      (∀ᶠ t : ℝ in 𝓝[<] x, (∀ i, Integrable (fun p => (T i p).kernel t) (μ i)) ∧
        (∑ i, ∫ p, (T i p).kernel t ∂μ i) = G t) →
      ∀ᶠ z in 𝓝 (x:ℂ), (∀ i, Integrable (fun p => (T i p).kernel z) (μ i)) ∧
        (∑ i, ∫ p, (T i p).kernel z ∂μ i) = G z :=
  Singularity.lemma_singularity hr hb hM

open AngularMixture in
/-- S.4.5 (`eq:tiny-angle`). The same comparison constant works throughout the
discarded angular interval. -/
theorem tiny_angle (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : ℝ, 0 < A ∧ ∀ {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
      {ψ : Test (Columns (n+2))}, Rates.feasible C n hα ψ →
      ∀ (V : Fin (n+2) → ℝ) {Δ v : ℝ}, 0 < Δ → 2*Δ < 1/4 → v ∈ Ioo (0:ℝ) (Δ^2) →
        signedGain ψ (FirstOrder.clrtLevel n hα).1 V v / v ≤
          A * (Δ⁻¹^2 * (∫ w in Δ..2*Δ, signedGain ψ (FirstOrder.clrtLevel n hα).1 V w) +
            (1+Q V)^(m+1) * Δ^m) :=
  AngularMixture.tiny_angle m hm

open ABC in
/-- S.4.5 (`sec:logproof`, `eq:ABC`). Propagation of integrability and the identity
from below one. The proof uses the infimum of failures and requires no assumption
of convergence at that point. -/
theorem continuation {r b M L : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hb : 0 < b) (hM : 0 < M) (hL : L ≤ 2) :
    ∃ δ P₀ : ℝ, 0 < δ ∧ 0 < P₀ ∧
      ∀ {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
        (A : ∀ i, ABC.Part (Y i)) (G : ℂ → ℂ),
      (∀ x ∈ Icc (1:ℝ) L, AnalyticAt ℂ G (x:ℂ)) →
      (∀ x ∈ Icc (1:ℝ) L, ∀ i, ∀ p ∈ (A i).keep, ((A i).T p).Regular x r b M δ P₀) →
      (∀ x ∈ Icc (1:ℝ) L, ∀ i, (A i).Tails x) →
      (∀ᶠ t in 𝓝[<] (1:ℝ), Holds A G t) →
      ∀ t ∈ Icc (1:ℝ) L, Holds A G t :=
  ABC.extend hr hb hM hL

/-- S.4.5–S.4.7 (`sec:logproof`). The gain and loss integrability estimates used
for the two uniform upper bounds. -/
theorem integrability (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ha : α < alphaZero) :
    AngularMixture.AngularIntegrable C n hα ∧ ∀ ψ, Rates.feasible C n hα ψ →
      ∀ l ∈ Ioo (1:ℝ) 2, Integrable (Upper.loss n hα ψ l) (columnsLaw 0 0) :=
  ABC.moments C n hα ha

/-! ## S.5. Implications for the LM test and confidence sets -/

open Conventional in
/-- S.5 (`eq:uniformsharp`). In the five-instrument design at 5%, one rule realizes
the local exponent for all nonzero h as well as the null disagreement rate. -/
theorem kms_local :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement 5 (1/20) 0 (knownRule 3 level_five) ψ δ ∧
      (∀ C, feasible C 3 level_five (asTest ψ 5)) ∧ invariant (asTest ψ 5) ∧
      (∀ S T, (asTest ψ 5).reject (-S,T) = (asTest ψ 5).reject (S,T) ∧
              (asTest ψ 5).reject (S,-T) = (asTest ψ 5).reject (S,T)) ∧
      ∀ u : ℝ → Fin 5 → ℝ, (∀ t, colSq (u t) = 1) →
        Tendsto (fun R => Real.log (disagreement (columnsLaw 0 (R • u R))
          (asTest ψ 5) (asTest (knownRule 3 level_five) 5)) / R^2) atTop (𝓝 (-(1/6))) ∧
        ∀ h : ℝ, h ≠ 0 →
          Tendsto (fun t => Real.log (pathGain (n := 3) level_five (u t) h t
            (asTest ψ 5)) / t) atTop (𝓝 (-(1/3))) ∧
          Tendsto (fun t => Real.log (pathSup (n := 3) level_five (u t) h t) / t)
            atTop (𝓝 (-(1/3))) :=
  Conventional.figure_four

open Conventional in
/-- Proposition S.2 (`prop:switch`). For α strictly below the threshold the scaled
LM disagreement has a positive limit even for radius-dependent tests and directions.
Agreement above any fixed cutoff is impossible. -/
theorem proposition_s2 (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) : SwitchResult C n hα :=
  Conventional.switch_below C n hα ht

open Conventional in
/-- S.5 (`prop:switch`). A level-5% rule switching at 160 in the KMS design
loses power at some identified alternative. -/
theorem kms_switch (ψ : Test (Columns 5))
    (hl : Level (structuralLaw figure 5) (fun θ => θ.1 = 0) (1/20) ψ)
    (hs : ∀ᵐ p ∂columnsLaw 0 0, 160 < colSq p.2 → ψ.reject p = (Switch.lm 5 level_five).reject p) :
    ∃ β π, β ≠ 0 ∧ π ≠ 0 ∧ power (structuralLaw figure 5) ψ (β,π) <
      power (structuralLaw figure 5) (clrtLevel 3 level_five).1 (β,π) :=
  Conventional.figure_switch ψ hl hs

open scoped Real ENNReal
open Arc

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {τ : Test (Columns (n+2))} {v : ℝ × ℝ}

open Raw in
/-- Corollary S.2 (`cor:setsrate`). The coefficient bound holds at every level
on all sets of finite measure, including bounded intervals. -/
theorem corollary_s2_interval {l : ℕ} (hτ : Arc.Rule C n hα τ)
    (Z : Matrix (Fin (n+2+l)) (Fin (n+2)) ℝ) (hz : Function.Injective Z.mulVec)
    (β : ℝ) (a : Fin (n+2) → ℝ) (I : Set ℝ) (hI : volume I < ∞) :
    length (rawLaw C Z (β,a)) (volume.restrict I)
      (symmDiff (rawSet C Z τ) (rawConfidence C Z (knownRule n hα))) ≤
      volume.real I * D C n hα (strength (designEquiv Z hz a) * axisNorm C β) :=
  Arc.raw_bound hτ.binary hτ.feasible Z hz β a I hI

/-- Corollary S.2 (`cor:setsrate`). The circular bound holds at every level. -/
theorem corollary_s2_circle (hτ : Arc.Rule C n hα τ) {w : Fin (n+2) → ℝ}
    (R : ℝ) (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1) :
    changed (clrtLevel n hα).1 τ R w v ≤ π*D C n hα R :=
  Arc.changed_bound hτ.binary hτ.feasible R hw hv

/-- Corollary S.2 (`cor:setsrate`). Below the threshold one common rule attains
both sharp arc rates simultaneously at every true line. -/
theorem corollary_s2_rates (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α < alphaZero) :
    ∃ τ : Test (Columns (n+2)), Rule C n hα τ ∧
      ∀ w : Fin (n+2) → ℝ, colSq w = 1 → ∀ v : ℝ × ℝ, v.1^2+v.2^2 = 1 →
        (LogRate (fun R => reduction (clrtLevel n hα).1 τ R w v) (1/4) ∧
          LogRate (fun R => best C n hα reduction R w v) (1/4)) ∧
        (LogRate (fun R => changed (clrtLevel n hα).1 τ R w v) (1/6) ∧
          LogRate (fun R => best C n hα changed R w v) (1/6)) :=
  Arc.conventional C n hα ht

/-- Corollary S.2 (`cor:setsrate`). First-order expected arc length of the CLRT
for every fixed level. -/
theorem corollary_s2_clrt (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {w : Fin (n+2) → ℝ}
    (hw : colSq w = 1) (hv : v.1^2+v.2^2 = 1) :
    Tendsto (fun R => R*expected (clrtLevel n hα).1 R w v) atTop (𝓝 (2*zStar hα)) :=
  Arc.clrt_limit n hα hw hv

end CLRT.Submission.Supplement
