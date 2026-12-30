module

public import CLRT.NuisanceAngle
public import CLRT.NuisanceGaussian
public import CLRT.Dichotomy

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CLRT.Nuisance
open Scale GaussianLimit

variable {k : ℕ} {τ M C A : ℝ} (i : Fin k) (μ : FinitePrior Alt)

private theorem mem_angle (x : Alt) : angle x ∈ Icc (0:ℝ) 1 := by
  have h := radius_pos x
  refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), (div_le_one (sq_pos_of_pos h)).mpr ?_⟩
  rw [radius, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem support_angle (hA : 0 < A) :
    (angularLaw i μ hA : Measure ℝ) (Icc (0:ℝ) 1)ᶜ = 0 := by
  simp only [angularLaw, ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply]
  exact Finset.sum_eq_zero fun x _ => by
    rw [indicator_of_notMem (show angle x ∉ (Icc (0:ℝ) 1)ᶜ from
      notMem_compl_iff.mpr (mem_angle x)), mul_zero]

variable {μs : ℕ → FinitePrior Alt} {a : ℕ → ℝ} {m : ℕ → ℕ}

/-- `eq:inverse`. Compact support ensures the derivative-weighted
angle laws have weakly convergent subsequences. -/
theorem extract_angular (μs : ℕ → FinitePrior Alt) (hp : ∀ j, 0 < a j) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (fun j => angularLaw i (μs (p j)) (hp (p j))) atTop (𝓝 ν) := by
  let P := fun j => angularLaw i (μs j) (hp j)
  have ht : IsTightMeasureSet {m | ∃ ν ∈ range P, (ν : Measure ℝ) = m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨Icc (0:ℝ) 1, isCompact_Icc, ?_⟩
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact (support_angle _ _ _).trans_le hε.le
  obtain ⟨ν, -, p, hm, hl⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq (x := P)
      (fun n => subset_closure (mem_range_self n))
  exact ⟨p,hm,ν,hl⟩

private theorem support_limit {hp : ∀ j, 0 < a j} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν)) :
    ∀ᵐ v ∂(ν : Measure ℝ), v ∈ Icc (0:ℝ) 1 := by
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isClosed_Icc (a := (0:ℝ)) (b := 1)).isOpen_compl
  simp only [support_angle, liminf_const, nonpos_iff_eq_zero] at hu
  exact ae_iff.mpr hu

private def density (C v : ℝ) := ENNReal.ofReal (Real.exp (C^2 * v / 2))

private theorem compare_tilt (C : ℝ) (ν : Measure ℝ)
    (hs : ∀ᵐ v ∂ν, v ∈ Icc (0:ℝ) 1) :
    ν ≤ ν.withDensity (density C) ∧
    ν.withDensity (density C) ≤ ENNReal.ofReal (Real.exp (C^2/2)) • ν := by
  constructor
  · have h : (fun _ : ℝ => (1 : ℝ≥0∞)) ≤ᵐ[ν] density C := by
      filter_upwards [hs] with v hv
      have h := hv.1
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by positivity))
    simpa only [withDensity_const,one_smul] using withDensity_mono h
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hs] with v hv
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg C) hv.2) (by norm_num)))

private theorem make_tilt (C : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ v ∂ν, v ∈ Icc (0:ℝ) 1)
    (hz : ∀ s, (∫ v, Real.exp (C^2*v/2) * angularIntegrand C s v ∂ν) = 0) :
    ∃ η : ProbabilityMeasure ℝ,
      (∀ᵐ v ∂(η : Measure ℝ), v ∈ Icc (0:ℝ) 1) ∧
      (∀ s, (∫ v, angularIntegrand C s v ∂(η : Measure ℝ)) = 0) ∧
      ∀ S : Set ℝ, MeasurableSet S →
        (η : Measure ℝ).real S ≤ Real.exp (C^2/2) * ν.real S := by
  let ρ := ν.withDensity (density C)
  let D := ρ univ
  obtain ⟨hl,hu⟩ := compare_tilt C ν hs
  have h₁ : 1 ≤ D := (measure_univ (μ := ν)).symm.le.trans (hl univ)
  have h₀ : D ≠ 0 := (zero_lt_one.trans_le h₁).ne'
  have ht : D ≠ ⊤ := by
    have h : D ≤ ENNReal.ofReal (Real.exp (C^2/2)) := by
      simpa only [smul_apply,smul_eq_mul,measure_univ,mul_one] using hu univ
    exact (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
  let η : ProbabilityMeasure ℝ :=
    ⟨D⁻¹ • ρ, ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.inv_mul_cancel h₀ ht⟩⟩
  have hab : (η : Measure ℝ) ≪ ν := (withDensity_absolutelyContinuous ν _).smul_left _
  refine ⟨η,hab.ae_le hs,?_,?_⟩
  · intro s
    have hd : Measurable (density C) := by unfold density; fun_prop
    change (∫ v, angularIntegrand C s v ∂(D⁻¹ • ρ)) = 0
    rw [integral_smul_measure, show ρ = ν.withDensity (density C) from rfl,
      integral_withDensity_eq_integral_toReal_smul hd
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [density, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      hz, mul_zero]
  intro S _
  have he : (η : Measure ℝ) S ≤ ENNReal.ofReal (Real.exp (C^2/2)) * ν S := by
    change D⁻¹ * ρ S ≤ _
    exact (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.mpr h₁)).trans (hu S)
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν S)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  exact h

/-- `eq:scale-growth`, Appendix D.2. A vanishing weighted angular
transform for the weak limit forces B/A → 0. The tilt used in D.1 is
constructed here and its absolute continuity and domination are proved. -/
theorem small_of_angular (hτ : 0 < τ) (hM : 3 < M)
    (ha : Tendsto a atTop atTop) (hp : ∀ j, 0 < a j)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν))
    (hC : 1 < C)
    (hz : ∀ s, (∫ v, Real.exp (C^2*v/2) * angularIntegrand C s v
      ∂(ν : Measure ℝ)) = 0) :
    Tendsto (fun j => (2:ℝ)^m j / a j) atTop (𝓝 0) := by
  obtain ⟨η,hs,he,hd⟩ := make_tilt C _ (support_limit i hl) hz
  exact small_ratio i hτ hM ha hp hm hN hl (η : Measure ℝ) hC hs he (Real.exp_pos _).le hd

/-- `eq:scale-growth` through `eq:gaussian-transform`. Given the weighted angular
identity from D.1 and the lower bound on N, choose a single sequence of scales
satisfying all three estimates of D.2 and extract the D.3 Gaussian limit. -/
theorem prepare (hτ : 0 < τ) (hM : 3 < M)
    (ha : Tendsto a atTop atTop) (hp : ∀ j, 0 < a j)
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν))
    (hC : 1 < C)
    (hz : ∀ s, (∫ v, Real.exp (C^2*v/2) * angularIntegrand C s v
      ∂(ν : Measure ℝ)) = 0) :
    ∃ m : ℕ → ℕ, (∀ l, Best i (μs l) (a l) τ M (m l)) ∧
      (∀ l x, 0 ≤ x → cdf i (μs l) (a l) (x * 2^m l) / mass i (μs l) (a l) τ (2^m l)
        ≤ K τ M * (1+x)^M) ∧
      Tendsto (fun l => (2:ℝ)^m l / a l) atTop (𝓝 0) ∧
      (∀ᶠ l in atTop, (mass i (μs l) (a l) τ (2^m l))⁻¹ ≤
        (2 * K τ M * (2/τ)^M) * (a l / 2^m l)^M) ∧
      ∃ (p : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧ DifferentiableOn ℂ f domain ∧
        f (1, 0) = 1 ∧ (∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)) ∧
        (∀ vs : List (ℂ × ℂ), TendstoLocallyUniformlyOn
          (fun n => partials vs (transform i (μs (p n)) (a (p n)) τ (2^m (p n))))
          (partials vs f) atTop domain) ∧
        ∃ K' : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖f (t, y)‖ ≤ K' * t ^ (-(M/2)) := by
  have hM' : 0 < M := by linarith
  choose m hm using fun l => exists_best i (μs l) (hp l) hτ hM'
  exact ⟨m, hm, fun l => growth i _ (hp l) hτ hM' (hm l),
    small_of_angular i hτ hM ha hp hm hN hl hC hz, inverse_mass i hτ hM' ha hm hN,
    transform_limit i hτ hM' hp hm⟩

/-- `eq:scale` and `eq:inverse`. From the escaping branch of the dichotomy
extract a subsequence with positive observation scales, the derivative bound
at every step, and a weak limit of the actual angular laws. -/
theorem extract_growing (hg : GrowingScale i τ μs) :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ) (hp : ∀ j, 0 < A j) (ν : ProbabilityMeasure ℝ),
      StrictMono p ∧ Tendsto A atTop atTop ∧
      (∀ j, Z τ (μs (p j)) * Real.exp (A j ^ 2 / (2*τ)) / A j ^ (k+4) ≤
        N i (A j) (μs (p j))) ∧
      Tendsto (fun j => angularLaw i (μs (p j)) (hp j)) atTop (𝓝 ν) := by
  obtain ⟨_, a, ha, hN, _⟩ := hg
  obtain ⟨p, hp, hs⟩ := extraction_of_frequently_atTop
    (((ha.eventually (eventually_gt_atTop 0)).and hN).frequently)
  obtain ⟨q, hq, ν, hl⟩ := extract_angular i (μs ∘ p) (a := a ∘ p) (fun j => (hs j).1)
  exact ⟨p ∘ q, a ∘ (p ∘ q), fun j => (hs (q j)).1, ν,
    hp.comp hq, ha.comp (hp.comp hq).tendsto_atTop, fun j => (hs (q j)).2, hl⟩

/-- `eq:scale-growth`. The normalized derivative weights still give
exponentially little mass to any fixed radial deviation. -/
theorem normalized_concentration (hτ : 0 < τ) (hM : 0 < M)
    (ha : Tendsto a atTop atTop)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ S : Finset (μs j).indices,
      (∀ x ∈ S, δ ≤ |radius x / a j - 1/τ|) →
      (∑ x ∈ S, derivativeWeight i (a j) (μs j) x) /
        mass i (μs j) (a j) τ (2^m j) ≤ Real.exp (-(τ*δ^2/8) * a j^2) := by
  let L := 2 * K τ M * (2/τ)^M
  have hL : 0 ≤ L := by have := K_pos τ M; unfold L; positivity
  let c := τ*δ^2/8
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [inverse_mass i hτ hM ha hm hN, hN,
    ha.eventually (concentration i hτ hδ), ha.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_mul_div_rpow_atTop M c hc).comp ha).eventually (eventually_ge_atTop L)]
      with j hi hn hrad hA hex
  intro S hS
  have hA' : 0 < a j := zero_lt_one.trans_le hA
  have he : (mass i (μs j) (a j) τ (2^m j))⁻¹ ≤ Real.exp (c * a j ^ 2) := by
    refine hi.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity) (div_le_self hA'.le (one_le_pow₀ (by norm_num))) hM.le) hL).trans ?_)
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos hA' M)).mp hex).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
  rw [div_eq_mul_inv]
  refine (mul_le_mul (hrad _ hn S hS) he (inv_nonneg.mpr (mass_pos i _ hA' _ _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold c
  congr 1
  ring

end CLRT.Nuisance
