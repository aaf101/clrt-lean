module

public import CLRT.Decision
public import CLRT.Likelihood
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Mixtures, uniform rates and the LM comparison

The proofs keep the test fixed while choosing a component of its
mixture to give the lower bound for a requested tolerance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace CLRT.Rates

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- The probability on component j+1 used after `eq:floor`. -/
def weight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private theorem weight_pos (j : ℕ) : 0 < weight j :=
  pow_pos (by norm_num) _

/-- The geometric probabilities used for `eq:uniformsharp` sum to one. -/
theorem weight_sum : HasSum weight 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2)
  unfold weight
  simp only [pow_succ]
  norm_num at h
  exact h

private theorem point_sum (ψ : ℕ → Test Ω) (x : Ω) :
    Summable (fun j => weight j * (ψ j).reject x) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_pos j).le ((ψ j).bounds x).1)
    (fun j => mul_le_of_le_one_right (weight_pos j).le ((ψ j).bounds x).2)
    weight_sum.summable

/-- A single, possibly randomized test mixing every component from
`eq:floor`. Neither the signal nor a tolerance enters its definition. -/
def mix (ψ : ℕ → Test Ω) : Test Ω where
  reject x := ∑' j, weight j * (ψ j).reject x
  measurable := Measurable.tsum (fun j => measurable_const.mul (ψ j).measurable)
  bounds x := by
    refine ⟨tsum_nonneg (fun j => mul_nonneg (weight_pos j).le ((ψ j).bounds x).1), ?_⟩
    exact ((point_sum ψ x).tsum_le_tsum
      (fun j => mul_le_of_le_one_right (weight_pos j).le ((ψ j).bounds x).2)
      weight_sum.summable).trans_eq weight_sum.tsum_eq

/-- Linearity of power for the countable mixture following
`eq:floor`. This also applies to finite restrictions of the null law. -/
theorem mix_integral (μ : Measure Ω) [IsFiniteMeasure μ] (ψ : ℕ → Test Ω) :
    HasSum (fun j => weight j * ∫ x, (ψ j).reject x ∂μ)
      (∫ x, (mix ψ).reject x ∂μ) := by
  have h : HasSum (fun j => ∫ x, weight j * (ψ j).reject x ∂μ)
      (∫ x, (mix ψ).reject x ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun j _ => weight j)
      (fun j => (measurable_const.mul (ψ j).measurable).aestronglyMeasurable)
      ?_ (ae_of_all _ fun _ => weight_sum.summable)
      (integrable_const _) (ae_of_all _ fun x => (point_sum ψ x).hasSum)
    intro j
    apply ae_of_all
    intro x
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos j),
      abs_of_nonneg ((ψ j).bounds x).1]
    exact mul_le_of_le_one_right (weight_pos j).le ((ψ j).bounds x).2
  simpa only [integral_const_mul] using h

/-- Identical size on each event determined by the conditioning
variable is preserved by the mixture in `eq:uniformsharp`. -/
theorem mix_size (μ : Measure Ω) [IsFiniteMeasure μ] (ψ : ℕ → Test Ω)
    (s : Set Ω) {c : ℝ} (h : ∀ j, (∫ x in s, (ψ j).reject x ∂μ) = c) :
    (∫ x in s, (mix ψ).reject x ∂μ) = c := by
  have hi := mix_integral (μ.restrict s) ψ
  simp only [h] at hi
  exact (hi.unique (weight_sum.mul_right c)).trans (one_mul c)

/-- The power gain at one law in `thm:log`. -/
def gain (μ : Measure Ω) (ψ φ : Test Ω) : ℝ :=
  (∫ x, ψ.reject x ∂μ) - ∫ x, φ.reject x ∂μ

/-- Individual component lower bounds carry through the mixture
provided that all components weakly improve power, as in `eq:floor`. -/
theorem component_le_gain (μ : Measure Ω) [IsFiniteMeasure μ] (ψ : ℕ → Test Ω)
    (φ : Test Ω) (hn : ∀ j, 0 ≤ gain μ (ψ j) φ) (j : ℕ) :
    weight j * gain μ (ψ j) φ ≤ gain μ (mix ψ) φ := by
  have h : HasSum (fun i => weight i * gain μ (ψ i) φ) (gain μ (mix ψ) φ) := by
    simp only [gain, mul_sub]
    simpa only [one_mul] using (mix_integral μ ψ).sub
      (weight_sum.mul_right (∫ x, φ.reject x ∂μ))
  exact (h.summable.le_tsum j (fun i _ => mul_nonneg (weight_pos i).le (hn i))).trans_eq
    h.tsum_eq

/-- Disagreement probability when φ is nonrandomized, as in
`thm:log` and `prop:switch`. -/
def disagreement (μ : Measure Ω) (ψ φ : Test Ω) : ℝ :=
  ∫ x, |ψ.reject x - φ.reject x| ∂μ

private theorem disagreement_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (ψ φ : Test Ω) : Integrable (fun x => |ψ.reject x - φ.reject x|) μ :=
  ((ψ.integrable μ).sub (φ.integrable μ)).abs

private theorem point_disagreement (ψ : ℕ → Test Ω) {φ : Test Ω} (hb : φ.Binary) (x : Ω) :
    HasSum (fun i => weight i * |(ψ i).reject x - φ.reject x|)
      |(mix ψ).reject x - φ.reject x| := by
  rcases hb x with h | h
  · simp only [h, sub_zero, abs_of_nonneg ((mix ψ).bounds x).1,
      abs_of_nonneg ((ψ _).bounds x).1]
    exact (point_sum ψ x).hasSum
  · have e (τ : Test Ω) : |τ.reject x - 1| = 1 - τ.reject x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (τ.bounds x).2)]
    simp only [h, e, mul_sub, mul_one]
    exact weight_sum.sub (point_sum ψ x).hasSum

/-- A binary reference rule makes disagreement linear under mixing.
Here we retain the contribution of any given component as used for
the lower bound in `eq:logpower`. -/
theorem component_le_disagreement (μ : Measure Ω) [IsFiniteMeasure μ]
    (ψ : ℕ → Test Ω) {φ : Test Ω} (hb : φ.Binary) (j : ℕ) :
    weight j * disagreement μ (ψ j) φ ≤ disagreement μ (mix ψ) φ := by
  unfold disagreement
  rw [← integral_const_mul]
  refine integral_mono ((disagreement_integrable μ (ψ j) φ).const_mul _)
    (disagreement_integrable μ (mix ψ) φ) ?_
  intro x
  have h := point_disagreement ψ hb x
  exact (h.summable.le_tsum j
    (fun i _ => mul_nonneg (weight_pos i).le (abs_nonneg _))).trans_eq h.tsum_eq

private theorem absorb {c d K : ℝ} (h : d < c) (hk : 0 < K) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-c * R ^ 2) ≤ K * Real.exp (-d * R ^ 2) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_div_atTop (Real.log K)
  filter_upwards [ht.eventually (eventually_gt_nhds (sub_neg.mpr h)),
    eventually_gt_atTop (0 : ℝ)] with R h₁ hR
  have hh := (lt_div_iff₀ (sq_pos_of_pos hR)).mp h₁
  calc
    _ ≤ Real.exp (Real.log K + -d * R ^ 2) := Real.exp_le_exp.mpr (by linarith only [hh])
    _ = _ := by rw [Real.exp_add, Real.exp_log hk]

/-- The passage from `eq:floor` to the uniform lower half of
`eq:uniformsharp`. The components and the mixture are fixed before
ε is chosen. Θ indexes all directions and means on the given sphere,
and a is the signed shift of S. The constants δ j need only be positive. -/
theorem uniform_lower (P : ℝ → Θ → Measure Ω) [∀ R θ, IsProbabilityMeasure (P R θ)]
    (a : ℝ → Θ → ℝ) (φ : Test Ω) (ψ : ℕ → Test Ω)
    (τ δ : ℕ → ℝ) (ht : Tendsto τ atTop (𝓝 (1 / 2))) (hd : ∀ j, 0 < δ j)
    (hf : ∀ j R θ, a R θ ≠ 0 →
      δ j * (a R θ) ^ 2 * Real.exp (-(1 - τ j) * R ^ 2 / 2) ≤
        gain (P R θ) (ψ j) φ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ θ, a R θ ≠ 0 →
      Real.exp (-(1 / 4 + ε) * R ^ 2) ≤ gain (P R θ) (mix ψ) φ / (a R θ) ^ 2 := by
  intro ε hε
  obtain ⟨j, hj⟩ := (ht.eventually (eventually_gt_nhds
    (show 1 / 2 - ε < (1 / 2 : ℝ) from sub_lt_self _ hε))).exists
  have h := absorb (show (1 - τ j) / 2 < 1 / 4 + ε by linarith)
    (mul_pos (weight_pos j) (hd j))
  filter_upwards [h] with R hR
  intro θ ha
  have hn (i : ℕ) : 0 ≤ gain (P R θ) (ψ i) φ :=
    (mul_nonneg (mul_nonneg (hd i).le (sq_nonneg _)) (Real.exp_pos _).le).trans (hf i R θ ha)
  rw [le_div_iff₀ (sq_pos_of_ne_zero ha)]
  calc
    _ ≤ weight j * δ j * Real.exp (-((1 - τ j) / 2) * R ^ 2) * (a R θ) ^ 2 :=
      mul_le_mul_of_nonneg_right hR (sq_nonneg _)
    _ = weight j *
        (δ j * (a R θ) ^ 2 * Real.exp (-(1 - τ j) * R ^ 2 / 2)) := by
      rw [show -((1 - τ j) / 2) * R ^ 2 = -(1 - τ j) * R ^ 2 / 2 by ring]
      ring
    _ ≤ weight j * gain (P R θ) (ψ j) φ :=
      mul_le_mul_of_nonneg_left (hf j R θ ha) (weight_pos j).le
    _ ≤ _ := component_le_gain _ ψ φ hn j

/-- The countable mixture for the converse part of `eq:logpower`.
For each fixed swap parameter θ j the lower bound need only hold
eventually in R, uniformly over the null direction. -/
theorem disagreement_lower (P : ℝ → Θ → Measure Ω) [∀ R u, IsProbabilityMeasure (P R u)]
    {φ : Test Ω} (hb : φ.Binary) (ψ : ℕ → Test Ω) (θ C : ℕ → ℝ)
    (ht : Tendsto θ atTop (𝓝 (1 / 4))) (hc : ∀ j, 0 < C j)
    (hf : ∀ j, ∀ᶠ R in atTop, ∀ u,
      C j * Real.exp (-(θ j / (1 + 2 * θ j)) * R ^ 2) ≤ disagreement (P R u) (ψ j) φ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ u,
      Real.exp (-(1 / 6 + ε) * R ^ 2) ≤ disagreement (P R u) (mix ψ) φ := by
  intro ε hε
  have he : Tendsto (fun j => θ j / (1 + 2 * θ j)) atTop (𝓝 (1 / 6)) := by
    have h := ht.div (tendsto_const_nhds.add (ht.const_mul 2))
      (by norm_num : (1 : ℝ) + 2 * (1 / 4) ≠ 0)
    norm_num [Pi.div_def] at h
    exact h
  obtain ⟨j, hj⟩ := (he.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))).exists
  filter_upwards [absorb hj (mul_pos (weight_pos j) (hc j)), hf j] with R hR hR'
  intro u
  rw [mul_assoc] at hR
  exact hR.trans ((mul_le_mul_of_nonneg_left (hR' u) (weight_pos j).le).trans
    (component_le_disagreement _ ψ hb j))

/-- Integrating either half of `eq:uniformsharp` and dividing by m_R.
For the upper bound take g to be any feasible gain. For the lower
bound take g to be that of the fixed rule. The two constants can be
chosen separately at each R. -/
theorem weighted_bounds [MeasurableSpace Θ] (W : Measure Θ)
    (a g : Θ → ℝ) (ha : Integrable (fun θ => a θ ^ 2) W) (hg : Integrable g W)
    (hm : 0 < ∫ θ, a θ ^ 2 ∂W) {l u : ℝ}
    (hz : ∀ θ, a θ = 0 → g θ = 0)
    (hb : ∀ θ, a θ ≠ 0 → g θ / a θ ^ 2 ∈ Icc l u) :
    (∫ θ, g θ ∂W) / (∫ θ, a θ ^ 2 ∂W) ∈ Icc l u := by
  have h (θ) : l * a θ ^ 2 ≤ g θ ∧ g θ ≤ u * a θ ^ 2 := by
    by_cases hθ : a θ = 0
    · simp [hθ, hz θ hθ]
    · have hp := sq_pos_of_ne_zero hθ
      exact ⟨(le_div_iff₀ hp).mp (hb θ hθ).1, (div_le_iff₀ hp).mp (hb θ hθ).2⟩
  rw [mem_Icc, le_div_iff₀ hm, div_le_iff₀ hm, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (ha.const_mul l) hg (fun θ => (h θ).1),
    integral_mono hg (ha.const_mul u) (fun θ => (h θ).2)⟩

/-- The exponential envelope formulation of logarithmic rates in
`eq:logpower`, with no continuity assumption on the supremum. -/
theorem log_limit {f : ℝ → ℝ} {c : ℝ}
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, Real.exp (-(c + ε) * R ^ 2) ≤ f R)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, f R ≤ Real.exp (-(c - ε) * R ^ 2)) :
    Tendsto (fun R => Real.log (f R) / R ^ 2) atTop (𝓝 (-c)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro t ht
    let ε := (-c - t) / 2
    have hp : 0 < ε := half_pos (sub_pos.mpr ht)
    filter_upwards [lo ε hp, eventually_gt_atTop (0 : ℝ)] with R h hR
    have hl := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at hl
    exact lt_of_lt_of_le (show t < -(c + ε) by unfold ε; linarith)
      ((le_div_iff₀ (sq_pos_of_pos hR)).mpr hl)
  · intro t ht
    let ε := (t - -c) / 2
    have hp : 0 < ε := half_pos (sub_pos.mpr ht)
    filter_upwards [lo ε hp, hi ε hp, eventually_gt_atTop (0 : ℝ)] with R h h' hR
    have hu := Real.log_le_log ((Real.exp_pos _).trans_le h) h'
    rw [Real.log_exp] at hu
    exact lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos hR)).mpr hu)
      (show -(c - ε) < t by unfold ε; linarith)

private theorem log_radius :
    Tendsto (fun R : ℝ => Real.log (R ^ 2) / R ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => (2 : ℝ) / R) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact div_nonneg (Real.log_nonneg (one_le_pow₀ hR)) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hp := zero_lt_one.trans_le hR
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ 2 * R / R ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [Real.log_le_sub_one_of_pos hp]
      _ = _ := by field_simp

private theorem signal_limit {f : ℝ → ℝ} {κ : ℝ} (hk : 0 < κ)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      κ * R ^ 2 * Real.exp (-(1 / 4 + ε) * R ^ 2) ≤ f R)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      f R ≤ R ^ 2 * Real.exp (-(1 / 4 - ε) * R ^ 2)) :
    Tendsto (fun R => Real.log (f R) / R ^ 2) atTop (𝓝 (-(1 / 4))) := by
  have h₁ (ε : ℝ) (he : 0 < ε) : ∀ᶠ R in atTop,
      Real.exp (-(1 / 4 + ε) * R ^ 2) ≤ f R / R ^ 2 := by
    filter_upwards [lo (ε / 2) (half_pos he), absorb
      (show 1 / 4 + ε / 2 < 1 / 4 + ε by linarith) hk,
      eventually_gt_atTop (0 : ℝ)] with R hl ha hR
    rw [le_div_iff₀ (sq_pos_of_pos hR)]
    apply (mul_le_mul_of_nonneg_right ha (sq_nonneg R)).trans
    linarith only [hl]
  have h₂ (ε : ℝ) (he : 0 < ε) : ∀ᶠ R in atTop,
      f R / R ^ 2 ≤ Real.exp (-(1 / 4 - ε) * R ^ 2) := by
    filter_upwards [hi ε he, eventually_gt_atTop (0 : ℝ)] with R hu hR
    rwa [div_le_iff₀ (sq_pos_of_pos hR), mul_comm]
  have h := (log_limit h₁ h₂).add log_radius
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [lo 1 zero_lt_one, eventually_gt_atTop (0 : ℝ)] with R h₀ hR
  have hp := (mul_pos (mul_pos hk (sq_pos_of_pos hR)) (Real.exp_pos _)).trans_le h₀
  simp only [Real.log_div hp.ne' (sq_pos_of_pos hR).ne', ← add_div, sub_add_cancel]

/-- The three power limits of `eq:logpower` once the integrated lower
bound, the uniform upper bound and the ordering A ≤ I ≤ G are in place.
Here κ is the positive constant m_R/R² for fixed coefficient weights. -/
theorem power_limits {A I G : ℝ → ℝ} {κ : ℝ} (hk : 0 < κ)
    (hAI : ∀ᶠ R in atTop, A R ≤ I R) (hIG : ∀ᶠ R in atTop, I R ≤ G R)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      κ * R ^ 2 * Real.exp (-(1 / 4 + ε) * R ^ 2) ≤ A R)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      G R ≤ R ^ 2 * Real.exp (-(1 / 4 - ε) * R ^ 2)) :
    Tendsto (fun R => Real.log (G R) / R ^ 2) atTop (𝓝 (-(1 / 4))) ∧
    Tendsto (fun R => Real.log (I R) / R ^ 2) atTop (𝓝 (-(1 / 4))) ∧
    Tendsto (fun R => Real.log (A R) / R ^ 2) atTop (𝓝 (-(1 / 4))) := by
  have h (f : ℝ → ℝ) (hl : ∀ᶠ R in atTop, A R ≤ f R) (hu : ∀ᶠ R in atTop, f R ≤ G R) :
      Tendsto (fun R => Real.log (f R) / R ^ 2) atTop (𝓝 (-(1 / 4))) := by
    apply signal_limit hk
    · intro ε hε
      filter_upwards [lo ε hε, hl] with R h₁ h₂
      exact h₁.trans h₂
    · intro ε hε
      filter_upwards [hu, hi ε hε] with R h₁ h₂
      exact h₁.trans h₂
  have hAG : ∀ᶠ R in atTop, A R ≤ G R := by
    filter_upwards [hAI, hIG] with R h₁ h₂
    exact h₁.trans h₂
  exact ⟨h G hAG (Eventually.of_forall (fun _ => le_rfl)), h I hAI hIG,
    h A (Eventually.of_forall (fun _ => le_rfl)) hAG⟩

private theorem neg_sq_half (a : ℝ) :
    HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-a) a := by
  have h := ((hasDerivAt_id' a).pow 2).neg.div_const 2
  convert h using 1
  push_cast
  ring

private theorem derivative_ratio (z : ℝ) :
    deriv (fun a => Scalar.ratio a z) = fun a =>
      Real.exp (-(a ^ 2) / 2) * (-a * Real.cosh (a * z) + Real.sinh (a * z) * z) := by
  funext a
  have h := ((neg_sq_half a).exp.mul ((hasDerivAt_id' a).mul_const z).cosh).deriv
  change deriv ((fun a => Real.exp (-(a ^ 2) / 2)) * (fun a => Real.cosh (a * z))) a = _
  rw [h]
  ring

/-- The curvature calculation following `thm:rates`. The coefficient
of a² in the Taylor expansion is half this second derivative. -/
theorem ratio_curvature (z : ℝ) :
    deriv (deriv (fun a => Scalar.ratio a z)) 0 = z ^ 2 - 1 := by
  rw [derivative_ratio]
  have hi := hasDerivAt_id' (0 : ℝ)
  have hz := hi.mul_const z
  have hg := (hi.neg.mul hz.cosh).add (hz.sinh.mul_const z)
  have h := ((neg_sq_half 0).exp.mul hg).deriv
  simpa [Pi.mul_def, Pi.add_def, Pi.neg_def, sq, sub_eq_add_neg, add_comm] using h

/-- Markov bound on the fraction of directions with a gain of at
least ε/R², following `thm:rates`. -/
theorem direction_fraction [MeasurableSpace Θ] {σ : Measure Θ} {g : Θ → ℝ}
    (hi : Integrable g σ) (hn : ∀ᵐ u ∂σ, 0 ≤ g u) {C ε R : ℝ}
    (he : 0 < ε) (hR : 0 < R) (hu : (∫ u, g u ∂σ) ≤ C / R ^ 4) :
    σ.real {u | ε / R ^ 2 ≤ g u} ≤ C / (ε * R ^ 2) := by
  have h := (mul_meas_ge_le_integral_of_nonneg hn hi (ε / R ^ 2)).trans hu
  apply (mul_le_mul_iff_right₀ (div_pos he (sq_pos_of_pos hR))).mp
  rw [show ε / R ^ 2 * (C / (ε * R ^ 2)) = C / R ^ 4 by field_simp]
  exact h

/-- The reverse triangle inequality used to transfer the CLRT–LM
disagreement limit uniformly over competitors in `prop:switch`. -/
theorem reverse_triangle (μ : Measure Ω) [IsFiniteMeasure μ] (ψ φ L : Test Ω) :
    |disagreement μ ψ L - disagreement μ φ L| ≤ disagreement μ ψ φ := by
  have hi := disagreement_integrable μ ψ L
  have hj := disagreement_integrable μ φ L
  unfold disagreement
  rw [← integral_sub hi hj]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (hi.sub hj).abs (disagreement_integrable μ ψ φ) ?_
  intro x
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le_abs_sub (ψ.reject x - L.reject x) (φ.reject x - L.reject x)

/-- `thm:rates` (i) implies the o(R⁻²) disagreement bound used by
`prop:switch`. The power three already suffices. -/
theorem inverse_cube_negligible {D : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hn : ∀ᶠ R in atTop, 0 ≤ D R)
    (hu : ∀ᶠ R in atTop, D R ≤ C / (1 + R) ^ 3) :
    Tendsto (fun R => R ^ 2 * D R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := tendsto_id.const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hn] with R h
    exact mul_nonneg (sq_nonneg R) h
  · filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with R h hR
    have hpow : R ^ 3 ≤ (1 + R) ^ 3 :=
      pow_le_pow_left₀ hR.le (le_add_of_nonneg_left zero_le_one) 3
    calc
      _ ≤ R ^ 2 * (C / R ^ 3) := mul_le_mul_of_nonneg_left
        (h.trans (div_le_div_of_nonneg_left hc (pow_pos hR _) hpow)) (sq_nonneg R)
      _ = _ := by field_simp

/-- The conventional-level upper bound of `thm:log` implies the
same o(R⁻²) conclusion for `prop:switch`. -/
theorem exponential_negligible {D : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ᶠ R in atTop, 0 ≤ D R)
    (hu : ∀ᶠ R in atTop, D R ≤ Real.exp (-c * R ^ 2)) :
    Tendsto (fun R => R ^ 2 * D R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => c * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hc
  have h : Tendsto (fun R : ℝ => R ^ 2 * Real.exp (-c * R ^ 2)) atTop (𝓝 0) := by
    have h' := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).div_const c
    rw [zero_div] at h'
    apply h'.congr'
    exact Eventually.of_forall (fun R => by
      simp only [Function.comp_apply, pow_one, neg_mul]
      field_simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hn] with R hR
    exact mul_nonneg (sq_nonneg R) hR
  · filter_upwards [hu] with R hR
    exact mul_le_mul_of_nonneg_left hR (sq_nonneg R)

/-- Transfer step in `prop:switch`. The competitor, the LM rule,
and the underlying law may each depend on R, including through u.
The error bound D applies to all such choices. -/
theorem lm_limit (P : ℝ → Measure Ω) [∀ R, IsProbabilityMeasure (P R)]
    (ψ φ L : ℝ → Test Ω) {D : ℝ → ℝ} {c : ℝ}
    (hu : ∀ᶠ R in atTop, disagreement (P R) (ψ R) (φ R) ≤ D R)
    (hd : Tendsto (fun R => R ^ 2 * D R) atTop (𝓝 0))
    (hl : Tendsto (fun R => R ^ 2 * disagreement (P R) (φ R) (L R)) atTop (𝓝 c)) :
    Tendsto (fun R => R ^ 2 * disagreement (P R) (ψ R) (L R)) atTop (𝓝 c) := by
  have hmin := hl.sub hd
  have hmax := hl.add hd
  rw [sub_zero] at hmin
  rw [add_zero] at hmax
  have hb : ∀ᶠ R in atTop,
      |disagreement (P R) (ψ R) (L R) - disagreement (P R) (φ R) (L R)| ≤ D R := by
    filter_upwards [hu] with R hR
    exact (reverse_triangle (P R) (ψ R) (φ R) (L R)).trans hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [hb] with R hR
    have h := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hR).2 (sq_nonneg R)
    linarith only [h]
  · filter_upwards [hb] with R hR
    have h := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hR).1 (sq_nonneg R)
    linarith only [h]

private theorem tail_exponent {q₀ R : ℝ} (hR : 4 * Real.sqrt q₀ ≤ R) :
    Real.exp (R * Real.sqrt q₀) * Real.exp (R * (-R) + (-R) ^ 2 / 2) ≤
      Real.exp (-(1 / 4) * R ^ 2) := by
  have hr : 0 ≤ R := (mul_nonneg (by norm_num) (Real.sqrt_nonneg q₀)).trans hR
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hR hr]

/-- Gaussian upper bound for any exact LM switch in `prop:switch`.
The scalar Y is the projection u'T, with Y² ≤ q. An exponential
Markov bound directly gives an envelope sufficient for the result. -/
theorem switch_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ L : Test Ω) (Y q : Ω → ℝ) {q₀ R : ℝ} (hR : 4 * Real.sqrt q₀ ≤ R)
    (hy : MeasurePreserving Y μ (gaussianReal R 1))
    (hq : ∀ᵐ x ∂μ, Y x ^ 2 ≤ q x)
    (hs : ∀ᵐ x ∂μ, q₀ < q x → ψ.reject x = L.reject x) :
    disagreement μ ψ L ≤ Real.exp (-(1 / 4) * R ^ 2) := by
  have hr : 0 ≤ R := (mul_nonneg (by norm_num) (Real.sqrt_nonneg q₀)).trans hR
  have hi : Integrable (fun x => Real.exp (-R * Y x)) μ :=
    hy.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (-R))
  have he : (∫ x, Real.exp (-R * Y x) ∂μ) = Real.exp (R * (-R) + (-R) ^ 2 / 2) := by
    have hm : Measurable (fun y : ℝ => Real.exp (-R * y)) := by fun_prop
    rw [← integral_map hy.measurable.aemeasurable hm.aestronglyMeasurable, hy.map_eq]
    change mgf id (gaussianReal R 1) (-R) = _
    rw [mgf_id_gaussianReal]
    simp
  apply le_trans _ (tail_exponent hR)
  rw [← he, ← integral_const_mul]
  refine integral_mono_ae (disagreement_integrable μ ψ L) (hi.const_mul _) ?_
  filter_upwards [hq, hs] with x hx h
  change |ψ.reject x - L.reject x| ≤ Real.exp (R * Real.sqrt q₀) * Real.exp (-R * Y x)
  rw [← Real.exp_add]
  by_cases ht : q₀ < q x
  · rw [h ht, sub_self, abs_zero]
    exact (Real.exp_pos _).le
  · have hle : Y x ≤ Real.sqrt q₀ :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (hx.trans (le_of_not_gt ht))))
    have hle' : |ψ.reject x - L.reject x| ≤ 1 := by
      obtain ⟨h₁, h₂⟩ := ψ.bounds x
      obtain ⟨h₃, h₄⟩ := L.bounds x
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact hle'.trans (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hle hr]))

/-- No fixed finite switch in `prop:switch`, given the positive scaled
CLRT–LM comparison and the uniform negligible disagreement envelope.
It suffices that the hypothesized switch hold eventually under the
sequence of null distributions indexed by R. -/
theorem no_switch (P : ℝ → Measure Ω) [∀ R, IsProbabilityMeasure (P R)]
    (ψ φ L : ℝ → Test Ω) {D : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ᶠ R in atTop, disagreement (P R) (ψ R) (φ R) ≤ D R)
    (hd : Tendsto (fun R => R ^ 2 * D R) atTop (𝓝 0))
    (hl : Tendsto (fun R => R ^ 2 * disagreement (P R) (φ R) (L R)) atTop (𝓝 c))
    (Y q : ℝ → Ω → ℝ) (hy : ∀ R, MeasurePreserving (Y R) (P R) (gaussianReal R 1))
    (hq : ∀ R, ∀ᵐ x ∂P R, Y R x ^ 2 ≤ q R x) (q₀ : ℝ) :
    ¬ ∀ᶠ R in atTop, ∀ᵐ x ∂P R, q₀ < q R x → (ψ R).reject x = (L R).reject x := by
  intro hs
  have h₁ := lm_limit P ψ φ L hu hd hl
  have h₂ : Tendsto (fun R => R ^ 2 * disagreement (P R) (ψ R) (L R)) atTop (𝓝 0) := by
    apply exponential_negligible (by norm_num : (0 : ℝ) < 1 / 4)
    · exact Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    · filter_upwards [hs, eventually_ge_atTop (4 * Real.sqrt q₀)] with R h hR
      exact switch_upper (P R) (ψ R) (L R) (Y R) (q R) hR (hy R) (hq R) h
  exact hc.ne' (tendsto_nhds_unique h₁ h₂)

section LM

/-- Conditional threshold for y given q,d in `prop:switch`. -/
def boundary (c : ℝ → ℝ) (q d : ℝ) : ℝ := c q * (1 - d / (q + c q))

variable {c F : ℝ → ℝ} {z ν f : ℝ}

private theorem correction_limit (hc : Tendsto c atTop (𝓝 z)) :
    Tendsto (fun q => q * c q / (q + c q)) atTop (𝓝 z) := by
  have ht : Tendsto (fun q => 1 + c q / q) atTop (𝓝 1) := by
    simpa only [id_eq, add_zero] using (hc.div_atTop tendsto_id).const_add 1
  have hh := hc.div ht one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  change c q / (1 + c q / q) = q * c q / (q + c q)
  rw [show 1 + c q / q = (q + c q) / q by rw [add_div, div_self hq.ne'],
    div_div_eq_mul_div, mul_comm]

private theorem scaled_boundary (c : ℝ → ℝ) (z q d : ℝ) :
    q * (boundary c q d - z) = q * (c q - z) - (q * c q / (q + c q)) * d := by
  unfold boundary
  simp only [div_eq_mul_inv]
  ring

/-- Threshold expansion in `prop:switch`, with z denoting c_*.
The calibration correction implies the corresponding slope correction. -/
theorem boundary_shift (hc : Tendsto c atTop (𝓝 z))
    (he : Tendsto (fun q => q * (c q - z)) atTop (𝓝 (z * ν))) (d : ℝ) :
    Tendsto (fun q => q * (boundary c q d - z)) atTop (𝓝 (z * (ν - d))) := by
  rw [mul_sub]
  simp only [scaled_boundary]
  exact he.sub ((correction_limit hc).mul_const d)

private theorem cdf_slope_bound (hF : ∀ y, F y ∈ Icc (0 : ℝ) 1) (hf : HasDerivAt F f z) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, |F y - F z| ≤ K * |y - z| := by
  have hc : ContinuousAt (dslope F z) z :=
    continuousAt_dslope_same.mpr hf.differentiableAt
  have hs : ∀ᶠ y in 𝓝 z, |dslope F z y| < |f| + 1 := by
    apply hc.abs.tendsto.eventually (p := fun t => t < |f| + 1)
    rw [dslope_same, hf.deriv]
    exact eventually_lt_nhds (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨δ, hd, hb⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨max (|f| + 1) (1 / δ), (div_pos zero_lt_one hd).trans_le (le_max_right _ _), ?_⟩
  intro y
  by_cases hy : |y - z| < δ
  · have h : |dslope F z y| < |f| + 1 := hb (by rwa [Real.dist_eq])
    have he := sub_smul_dslope F z y
    rw [smul_eq_mul] at he
    rw [← he, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.le.trans (le_max_left _ _)) (abs_nonneg _)
  · have h : |F y - F z| ≤ 1 := by
      obtain ⟨h₁, h₂⟩ := hF y
      obtain ⟨h₃, h₄⟩ := hF z
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ 1 := h
      _ = 1 / δ * δ := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_of_not_gt hy) hd.le
        ((div_pos zero_lt_one hd).le.trans (le_max_right _ _))

private theorem scaled_cdf (hc : Tendsto c atTop (𝓝 z))
    (he : Tendsto (fun q => q * (c q - z)) atTop (𝓝 (z * ν)))
    (hf : HasDerivAt F f z) (hz : 0 < z) (hp : 0 < f) (d : ℝ) :
    Tendsto (fun q => q * |F (boundary c q d) - F z|) atTop (𝓝 (z * f * |d - ν|)) := by
  have hs := boundary_shift hc he d
  have hb : Tendsto (fun q => boundary c q d) atTop (𝓝 z) := by
    have hh := (hs.div_atTop tendsto_id).add_const z
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    rw [id_eq, mul_div_cancel_left₀ _ hq.ne', sub_add_cancel]
  have ht : Tendsto (fun q => dslope F z (boundary c q d)) atTop (𝓝 f) := by
    have hx := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hb
    rw [dslope_same, hf.deriv] at hx
    exact hx
  have h := (hs.mul ht).abs
  rw [abs_mul, abs_mul, abs_of_pos hz, abs_of_pos hp, abs_sub_comm ν,
    mul_right_comm z] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hh := sub_smul_dslope F z (boundary c q d)
  rw [smul_eq_mul] at hh
  rw [mul_assoc, hh, abs_mul, abs_of_pos hq]

/-- Conditional disagreement limit in `prop:switch`, integrating over
the residual d. The law ρ may be any probability measure with finite
first absolute moment, and f is the derivative of the reference CDF F
at z = c_*. -/
theorem conditional_lm_limit (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun d => |d|) ρ)
    (hc : Tendsto c atTop (𝓝 z))
    (he : Tendsto (fun q => q * (c q - z)) atTop (𝓝 (z * ν)))
    (hm : Measurable F) (hF : ∀ y, F y ∈ Icc (0 : ℝ) 1)
    (hf : HasDerivAt F f z) (hz : 0 < z) (hp : 0 < f) :
    Tendsto (fun q => q * ∫ d, |F (boundary c q d) - F z| ∂ρ) atTop
      (𝓝 (z * f * ∫ d, |d - ν| ∂ρ)) := by
  obtain ⟨K, hK, hLip⟩ := cdf_slope_bound hF hf
  let A := |z * ν| + 1
  let B := |z| + 1
  have hA : ∀ᶠ q in atTop, |q * (c q - z)| < A :=
    he.abs.eventually (eventually_lt_nhds (lt_add_of_pos_right _ zero_lt_one))
  have hB : ∀ᶠ q in atTop, |q * c q / (q + c q)| < B :=
    (correction_limit hc).abs.eventually (eventually_lt_nhds (lt_add_of_pos_right _ zero_lt_one))
  simp_rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun d => K * (A + B * |d|))
  · apply Eventually.of_forall
    intro q
    have hb : Measurable (boundary c q) := by unfold boundary; fun_prop
    exact (measurable_const.mul (((hm.comp hb).sub measurable_const).norm)).aestronglyMeasurable
  · filter_upwards [hA, hB] with q h₁ h₂
    apply ae_of_all
    intro d
    change ‖q * |F (boundary c q d) - F z|‖ ≤ K * (A + B * |d|)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    calc
      _ ≤ |q| * (K * |boundary c q d - z|) :=
        mul_le_mul_of_nonneg_left (hLip _) (abs_nonneg _)
      _ = K * |q * (boundary c q d - z)| := by rw [abs_mul]; ring
      _ ≤ K * (A + B * |d|) := by
        rw [scaled_boundary]
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply (abs_sub _ _).trans
        rw [abs_mul (q * c q / (q + c q))]
        exact add_le_add h₁.le (mul_le_mul_of_nonneg_right h₂.le (abs_nonneg _))
  · exact ((integrable_const A).add (hi.const_mul B)).const_mul K
  · exact ae_of_all _ (scaled_cdf hc he hf hz hp)

private theorem point_lift {D : ℝ → ℝ} {L : ℝ}
    (ht : Tendsto (fun q => q * D q) atTop (𝓝 L)) (y w : ℝ) :
    Tendsto (fun R : ℝ => R ^ 2 * D ((R + y) ^ 2 + w)) atTop (𝓝 L) := by
  let q (R : ℝ) := (R + y) ^ 2 + w
  have hq : Tendsto q atTop atTop := tendsto_atTop_add_const_right _ _
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hr : Tendsto (fun R => q R / R ^ 2) atTop (𝓝 1) := by
    have h₁ := ((tendsto_id.const_div_atTop y).const_add 1).pow 2
    have h₂ := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_div_atTop w
    have h := h₁.add h₂
    simp only [id_eq, add_zero, one_pow] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold q
    field_simp
  have h := (ht.comp hq).div hr one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hq.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with R hR hR'
  change q R * D (q R) / (q R / R ^ 2) = R ^ 2 * D (q R)
  field_simp

/-- Averaging the conditional limit in `prop:switch`. Couple the laws
by q = (R+Y)² + W with W nonnegative. The inequality R² ≤ 2q + 2Y²
provides an integrable envelope without splitting the Gaussian tail. -/
theorem unconditional_lm_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y W : Ω → ℝ} (hy : Measurable Y) (hw : Measurable W)
    (hn : ∀ᵐ x ∂μ, 0 ≤ W x) (hi : Integrable (fun x => Y x ^ 2) μ)
    {D : ℝ → ℝ} (hm : Measurable D) (hb : ∀ q, D q ∈ Icc (0 : ℝ) 1)
    {L : ℝ} (ht : Tendsto (fun q => q * D q) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ => R ^ 2 * ∫ x, D ((R + Y x) ^ 2 + W x) ∂μ) atTop (𝓝 L) := by
  obtain ⟨b, hbig⟩ := eventually_atTop.mp (ht.eventually
    (eventually_lt_nhds (lt_add_of_pos_right _ zero_lt_one)))
  let C := max (L + 1) b
  have hC (q : ℝ) (hq : 0 ≤ q) : q * D q ≤ C := by
    rcases le_total b q with h | h
    · exact (hbig q h).le.trans (le_max_left _ _)
    · exact (mul_le_of_le_one_right hq (hb q).2).trans (h.trans (le_max_right _ _))
  have h : Tendsto (fun R : ℝ => ∫ x, R ^ 2 * D ((R + Y x) ^ 2 + W x) ∂μ)
      atTop (𝓝 (∫ _ : Ω, L ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * C + 2 * Y x ^ 2)
    · apply Eventually.of_forall
      intro R
      exact (measurable_const.mul (hm.comp (by fun_prop))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro R
      filter_upwards [hn] with x hx
      let q := (R + Y x) ^ 2 + W x
      have hq : 0 ≤ q := add_nonneg (sq_nonneg _) hx
      change ‖R ^ 2 * D q‖ ≤ 2 * C + 2 * Y x ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hb q).1)]
      have he : R ^ 2 ≤ 2 * q + 2 * Y x ^ 2 := by
        unfold q
        linarith only [sq_nonneg (R + 2 * Y x), hx]
      have hj := mul_le_mul_of_nonneg_right he (hb q).1
      linarith only [hj, hC q hq, mul_le_of_le_one_right (sq_nonneg (Y x)) (hb q).2]
    · exact (integrable_const _).add (hi.const_mul _)
    · exact ae_of_all _ (fun x => point_lift ht (Y x) (W x))
  simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using h

end LM

/-- The CLRT–LM limit in `prop:switch` for the product-coordinate
formula. Under the null the conditional disagreement given q,d is
the absolute difference of the two CDF values. This integrates that
formula jointly over d and q = (R+Y)² + W. -/
theorem clrt_lm_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y W : Ω → ℝ} (hy : Measurable Y) (hw : Measurable W)
    (hn : ∀ᵐ x ∂μ, 0 ≤ W x) (hi : Integrable (fun x => Y x ^ 2) μ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hd : Integrable (fun d => |d|) ρ)
    {c F : ℝ → ℝ} {z ν f : ℝ}
    (hmc : Measurable c) (hc : Tendsto c atTop (𝓝 z))
    (he : Tendsto (fun q => q * (c q - z)) atTop (𝓝 (z * ν)))
    (hm : Measurable F) (hF : ∀ y, F y ∈ Icc (0 : ℝ) 1)
    (hf : HasDerivAt F f z) (hz : 0 < z) (hp : 0 < f) :
    Tendsto (fun R : ℝ => R ^ 2 * ∫ x, ∫ d,
      |F (boundary c ((R + Y x) ^ 2 + W x) d) - F z| ∂ρ ∂μ)
      atTop (𝓝 (z * f * ∫ d, |d - ν| ∂ρ)) := by
  let B (q d : ℝ) := |F (boundary c q d) - F z|
  let D (q : ℝ) := ∫ d, B q d ∂ρ
  have hb : Measurable (Function.uncurry B) := by
    have hq : Measurable (fun p : ℝ × ℝ => boundary c p.1 p.2) := by
      unfold boundary
      fun_prop
    exact ((hm.comp hq).sub measurable_const).norm
  have hD : Measurable D := (hb.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable
  have hbd (q d : ℝ) : B q d ≤ 1 := by
    obtain ⟨ha, hb'⟩ := hF (boundary c q d)
    obtain ⟨hc', hd'⟩ := hF z
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hmD (q) : D q ∈ Icc (0 : ℝ) 1 := by
    have hmq : Measurable (B q) := hb.comp measurable_prodMk_left
    have hint : Integrable (B q) ρ := by
      refine (integrable_const (1 : ℝ)).mono' hmq.aestronglyMeasurable ?_
      apply ae_of_all
      intro d
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ B q d from abs_nonneg _)]
      exact hbd q d
    refine ⟨integral_nonneg (fun d => abs_nonneg _), ?_⟩
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hint (integrable_const (1 : ℝ)) (hbd q)
  exact unconditional_lm_limit μ hy hw hn hi hD hmD
    (conditional_lm_limit ρ hd hc he hm hF hf hz hp)

/-- Strict positivity in `prop:switch` only uses the absence of
a point mass of probability one at ν. -/
theorem lm_constant_pos (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hd : Integrable (fun d => |d|) ρ) {z f ν : ℝ}
    (hz : 0 < z) (hf : 0 < f) (hne : 0 < ρ {d | d ≠ ν}) :
    0 < z * f * ∫ d, |d - ν| ∂ρ := by
  have hi : Integrable (fun d => |d - ν|) ρ := by
    apply (hd.add (integrable_const |ν|)).mono'
    · exact (measurable_id.sub measurable_const).norm.aestronglyMeasurable
    · exact ae_of_all _ (fun d => by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        exact abs_sub _ _)
  apply mul_pos (mul_pos hz hf)
  rw [integral_pos_iff_support_of_nonneg (fun d => abs_nonneg _) hi]
  have hs : Function.support (fun d => |d - ν|) = {d | d ≠ ν} := by
    ext d
    simp [Function.support, sub_eq_zero]
  rwa [hs]

/-- Signal squared along the fixed-covariance sequence used to
interpret `eq:uniformsharp` following `thm:rates`. -/
def kmsSignal (h t : ℝ) : ℝ := 4 / 3 * (t - h * Real.sqrt t + h ^ 2)

/-- The ratio of joint signal squared to concentration in the
fixed-covariance example following `thm:rates`. -/
theorem kms_scaling (h : ℝ) :
    Tendsto (fun t => kmsSignal h t / t) atTop (𝓝 (4 / 3)) := by
  have ht := (((Real.tendsto_sqrt_atTop.const_div_atTop h).const_sub 1).add
    (tendsto_id.const_div_atTop (h ^ 2))).const_mul (4 / 3 : ℝ)
  rw [sub_zero, add_zero, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hp
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr hp
  have he : h / Real.sqrt t = h * Real.sqrt t / t := by
    rw [div_eq_div_iff hs.ne' hp.ne', mul_assoc, ← sq, Real.sq_sqrt hp.le]
  rw [id_eq, he, kmsSignal]
  field_simp

/-- The -1/3 exponent in the fixed-covariance example following
`thm:rates`. The input is `eq:uniformsharp` along the specified path,
and g can represent either the fixed rule or the power envelope. -/
theorem kms_limit {h : ℝ} (hh : h ≠ 0) {g : ℝ → ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      g t / h ^ 2 ∈ Icc (Real.exp (-(1 / 4 + ε) * kmsSignal h t))
        (Real.exp (-(1 / 4 - ε) * kmsSignal h t))) :
    Tendsto (fun t => Real.log (g t) / t) atTop (𝓝 (-(1 / 3))) := by
  have ht (c : ℝ) : Tendsto (fun t => (Real.log (h ^ 2) - c * kmsSignal h t) / t)
      atTop (𝓝 (-c * (4 / 3))) := by
    have he := (tendsto_id.const_div_atTop (Real.log (h ^ 2))).sub
      ((kms_scaling h).const_mul c)
    simpa only [id_eq, zero_sub, neg_mul, sub_div, mul_div_assoc] using he
  have he (ε : ℝ) (hp : 0 < ε) : ∀ᶠ t in atTop,
      Real.log (h ^ 2) - (1 / 4 + ε) * kmsSignal h t ≤ Real.log (g t) ∧
      Real.log (g t) ≤ Real.log (h ^ 2) - (1 / 4 - ε) * kmsSignal h t := by
    filter_upwards [hb ε hp] with t h₁
    have h₂ := sq_pos_of_ne_zero hh
    have h₃ := (Real.exp_pos _).trans_le h₁.1
    have h₄ := (div_pos_iff_of_pos_right h₂).mp h₃
    have hl := Real.log_le_log (Real.exp_pos _) h₁.1
    have hu := Real.log_le_log h₃ h₁.2
    rw [Real.log_div h₄.ne' h₂.ne', Real.log_exp] at hl hu
    constructor <;> linarith only [hl, hu]
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let ε := (-(1 / 3) - a) / 2
    have hp : 0 < ε := half_pos (sub_pos.mpr ha)
    have hlt : a < -(1 / 4 + ε) * (4 / 3) := by unfold ε; linarith
    filter_upwards [he ε hp, (ht _).eventually (eventually_gt_nhds hlt),
      eventually_gt_atTop (0 : ℝ)] with t h₁ h₂ h₃
    exact h₂.trans_le (div_le_div_of_nonneg_right h₁.1 h₃.le)
  · intro a ha
    let ε := (a - -(1 / 3)) / 2
    have hp : 0 < ε := half_pos (sub_pos.mpr ha)
    have hlt : -(1 / 4 - ε) * (4 / 3) < a := by unfold ε; linarith
    filter_upwards [he ε hp, (ht _).eventually (eventually_lt_nhds hlt),
      eventually_gt_atTop (0 : ℝ)] with t h₁ h₂ h₃
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right h₁.2 h₃.le) h₂

end CLRT.Rates
end
