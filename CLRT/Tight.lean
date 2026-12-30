module

public import CLRT.Scale
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped NNReal ENNReal
namespace CLRT.Scale

abbrev Quadrant := ℝ≥0 × ℝ≥0

def embedAlt (x : Alt) : Quadrant := (⟨x.a,x.ha.le⟩, ⟨x.b,x.hb⟩)

def G (τ : ℝ) (x : Quadrant) := Real.exp (τ * ((x.1:ℝ)^2 + (x.2:ℝ)^2) / 2)

def prior (μ : FinitePrior Alt) : ProbabilityMeasure Quadrant :=
  ⟨∑ i : μ.indices, ENNReal.ofReal (μ.weight i) • Measure.dirac (embedAlt i), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => μ.nonneg i), μ.total, ENNReal.ofReal_one]⟩

theorem prior_integrable (μ : FinitePrior Alt) (f : Quadrant → ℝ) :
    Integrable f (prior μ : Measure Quadrant) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem prior_integral (μ : FinitePrior Alt) (f : Quadrant → ℝ) :
    (∫ x, f x ∂(prior μ : Measure Quadrant)) = ∑ i, μ.weight i * f (embedAlt i) := by
  refine (integral_finsetSum_measure (integrable_finsetSum_measure.mp (prior_integrable μ f))).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (μ.nonneg i), smul_eq_mul]

private theorem tail_lower {τ : ℝ} (hτ : 0 < τ) (M : ℝ) :
    ∃ K : Set Quadrant, IsCompact K ∧ Kᶜ ⊆ {x | M ≤ G τ x} := by
  obtain ⟨t, ht⟩ := (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop M)).exists
  let r : ℝ≥0 := ⟨Real.sqrt (2*t/τ), Real.sqrt_nonneg _⟩
  refine ⟨Icc 0 (r,r), isCompact_Icc, ?_⟩
  intro x hx
  apply le_trans ht
  apply Real.exp_le_exp.mpr
  have h : ¬ x.1 ≤ r ∨ ¬ x.2 ≤ r := by
    by_contra! h
    exact hx (show x ∈ Icc (0:Quadrant) (r,r) from ⟨bot_le, h⟩)
  have hr : 2*t/τ ≤ (r:ℝ)^2 := by
    by_cases h : 0 ≤ 2*t/τ
    · exact (Real.sq_sqrt h).symm.le
    exact (le_of_not_ge h).trans (sq_nonneg _)
  have hs : 2*t/τ ≤ (x.1:ℝ)^2 + (x.2:ℝ)^2 := by
    apply hr.trans
    rcases h with h|h
    · exact (pow_le_pow_left₀ r.coe_nonneg (NNReal.coe_le_coe.mpr (le_of_not_ge h)) 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ r.coe_nonneg (NNReal.coe_le_coe.mpr (le_of_not_ge h)) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  linarith only [(div_le_iff₀ hτ).mp hs]

/-- Appendix B.2, `sec:escape`. Bounded exponential moments imply
tightness of the original finitely supported priors on the closed quadrant. -/
theorem tight {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) {μ : ℕ → FinitePrior Alt}
    (hb : ∀ j, Z τ (μ j) ≤ C) :
    IsTightMeasureSet {m | ∃ ν ∈ range (prior ∘ μ), (ν : Measure Quadrant) = m} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε he
  obtain ⟨u, hu, hu'⟩ := exists_between he
  have hu₁ : u ≠ ⊤ := (hu'.trans_le le_top).ne
  have hu₂ := ENNReal.toReal_pos hu.ne' hu₁
  obtain ⟨K, hK, hx⟩ := tail_lower hτ (C/u.toReal)
  refine ⟨K,hK,?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  let P : Measure Quadrant := prior (μ j)
  have hf : (∫ x, G τ x ∂P) ≤ C := by
    rw [show P = (prior (μ j) : Measure Quadrant) from rfl, prior_integral]
    exact hb j
  have hi := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (Real.exp_pos _).le) (prior_integrable (μ j) (G τ)) (C/u.toReal)).trans hf
  refine (measure_mono (μ := P) hx).trans (le_trans ?_ hu'.le)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hu₁]
  change P.real _ ≤ u.toReal
  apply (mul_le_mul_iff_right₀ (div_pos hC hu₂)).mp
  rw [div_mul_cancel₀ _ hu₂.ne']
  exact hi

private theorem bound_limit {τ C : ℝ} {μ : ℕ → FinitePrior Alt} {P : ProbabilityMeasure Quadrant}
    (hb : ∀ j, Z τ (μ j) ≤ C) (hl : Tendsto (prior ∘ μ) atTop (𝓝 P)) :
    (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C := by
  let g (n : ℕ) (x : Quadrant) := min (G τ x) (n:ℝ)
  have hc (n : ℕ) : Continuous (g n) := by unfold g G; fun_prop
  have hn (n : ℕ) (x : Quadrant) : 0 ≤ g n x :=
    le_min (Real.exp_pos _).le (by positivity)
  have hm (n : ℕ) (x : Quadrant) : ‖g n x‖ ≤ (n:ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn n x)]
    exact min_le_right _ _
  have he : (fun x => ENNReal.ofReal (G τ x)) =
      fun x => ⨆ n, ENNReal.ofReal (g n x) := by
    funext x
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,ht⟩ := exists_nat_gt (G τ x)
    exact le_iSup_of_le n (by simp [g, min_eq_left ht.le])
  rw [he, lintegral_iSup (fun n => (hc n).measurable.ennreal_ofReal) (by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hnm)))]
  refine iSup_le fun n => ?_
  have hi : Integrable (g n) (P : Measure Quadrant) :=
    Integrable.of_bound (hc n).aestronglyMeasurable n (ae_of_all _ (hm n))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hn n))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le
    _ (hc n) (hm n) hl)
  filter_upwards with j
  simp only [Function.comp_apply, prior_integral]
  refine le_trans ?_ (hb j)
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) ((μ j).nonneg x)

private theorem tail_estimate {τ : ℝ} (hτ : 0 < τ) (L : ℕ) (μ : FinitePrior Alt) :
    let r := ∑ x : μ.indices with L ≤ ⌊radius x.val⌋₊, tilted τ μ x
    1 - Real.exp (τ * (L:ℝ)^2 / 2) / Z τ μ ≤ r ∧ r ≤ 1 := by
  intro r
  let S := Finset.univ.filter fun x : μ.indices => ¬ L ≤ ⌊radius x.val⌋₊
  have he : r + ∑ x ∈ S, tilted τ μ x = 1 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans (tilted_total τ μ)
  have hz := Z_pos τ μ
  constructor
  · have hl : ∑ x ∈ S, tilted τ μ x ≤ Real.exp (τ * (L:ℝ)^2 / 2) / Z τ μ := by
      simp only [tilted, ← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hz.le
      calc
        _ ≤ ∑ x ∈ S, μ.weight x * Real.exp (τ * (L:ℝ)^2 /2) := by
          apply Finset.sum_le_sum
          intro x hx
          have hr : radius x < (L:ℝ) := lt_of_not_ge fun h =>
            (Finset.mem_filter.mp hx).2 (Nat.le_floor h)
          have hs : radius x ^ 2 = x.val.a ^ 2 + x.val.b ^ 2 :=
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
          rw [tilt, Real.exp_le_exp, ← hs]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (radius_pos x).le hr.le _) hτ.le) (by norm_num)
        _ ≤ ∑ x, μ.weight x * Real.exp (τ * (L:ℝ)^2 / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => mul_nonneg (μ.nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Finset.sum_mul, μ.total, one_mul]
    linarith
  · exact le_of_le_of_eq (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
      div_nonneg (mul_nonneg (μ.nonneg x) (Real.exp_pos _).le) hz.le)) he

theorem escapes_of_Z {τ : ℝ} (hτ : 0 < τ) {μ : ℕ → FinitePrior Alt}
    (h : Tendsto (fun j => Z τ (μ j)) atTop atTop) : Escapes τ μ := by
  intro L
  have hl := tendsto_const_nhds (x := Real.exp (τ*(L:ℝ)^2/2)) |>.div_atTop h
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  rw [sub_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds
    (fun j => (tail_estimate hτ L (μ j)).1) (fun j => (tail_estimate hτ L (μ j)).2)

/-- `sec:escape`, Appendix B.2. If escape fails we can retain probability
measures by passing to a subsequence on which the normalizers are bounded.
The limit allows a = 0 and has a finite exponential moment. -/
theorem nonescape_limit {τ : ℝ} (hτ : 0 < τ) {μ : ℕ → FinitePrior Alt}
    (h : ¬ Escapes τ μ) :
    ∃ (C : ℝ) (P : ProbabilityMeasure Quadrant) (j : ℕ → ℕ),
      0 < C ∧ StrictMono j ∧ (∀ l, Z τ (μ (j l)) ≤ C) ∧
      Tendsto (prior ∘ μ ∘ j) atTop (𝓝 P) ∧
      (∫⁻ x, ENNReal.ofReal (G τ x) ∂(P : Measure Quadrant)) ≤ ENNReal.ofReal C := by
  have h' := mt (escapes_of_Z hτ) h
  rw [tendsto_atTop] at h'
  obtain ⟨C,hb⟩ := not_forall.mp h'
  obtain ⟨j,hj,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  have hC := (Z_pos τ (μ (j 0))).trans (lt_of_not_ge (hb 0))
  have hu : ∀ n, Z τ ((μ ∘ j) n) ≤ C := fun n => le_of_not_ge (hb n)
  have hc := isCompact_closure_of_isTightMeasureSet (tight hτ hC hu)
  obtain ⟨P, _, s, hs, hl⟩ := hc.tendsto_subseq (x := prior ∘ μ ∘ j)
    (fun n => subset_closure (mem_range_self n))
  have hv : ∀ n, Z τ ((μ ∘ (j ∘ s)) n) ≤ C := fun n => hu (s n)
  exact ⟨C, P, j ∘ s, hC, hj.comp hs, hv, hl, bound_limit hv hl⟩

end CLRT.Scale
