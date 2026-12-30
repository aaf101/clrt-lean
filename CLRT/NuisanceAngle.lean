module

public import CLRT.Nuisance
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Nuisance
open Scale

variable {k : ℕ} {τ M A : ℝ} (i : Fin k) (μ : FinitePrior Alt)

/-- `eq:inverse`. The angle variable v = a²/R². -/
def angle (x : Alt) := x.a ^ 2 / radius x ^ 2

private theorem angle_root (x : Alt) : Real.sqrt (1 - angle x) = x.b / radius x := by
  have hr := radius_pos x
  have h : radius x ^ 2 = x.a^2 + x.b^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show 1 - angle x = (x.b / radius x)^2 by
    unfold angle
    rw [div_pow]
    field_simp
    linarith]
  exact Real.sqrt_sq (div_nonneg x.hb hr.le)

/-- The angular probability under the derivative weights of `eq:scale`. -/
def angularLaw (hA : 0 < A) : ProbabilityMeasure ℝ :=
  ⟨∑ x : μ.indices, ENNReal.ofReal (derivativeWeight i A μ x) •
    Measure.dirac (angle x), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg i μ hA x),
      derivativeWeight_total _ hA _, ENNReal.ofReal_one]⟩

private def lowerAngle (τ s : ℝ) := {v : ℝ | τ⁻¹ * Real.sqrt (1-v) < s}

private theorem angular_lower (hA : 0 < A) (τ s : ℝ) :
    (angularLaw i μ hA : Measure ℝ) (lowerAngle τ s) =
      ENNReal.ofReal (∑ x : μ.indices with τ⁻¹ * Real.sqrt (1-angle x.val) < s,
        derivativeWeight i A μ x) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg i μ hA x)]
  simp only [angularLaw, ProbabilityMeasure.coe_mk, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : τ⁻¹ * Real.sqrt (1 - angle x.val) < s <;> simp [indicator, lowerAngle, h]

private theorem angle_implies (x : Alt) {s : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (hs : 0 < s) (h : τ⁻¹ * Real.sqrt (1 - angle x) < s)
    (hr : radius x / A ≤ 2 / τ) : x.b ≤ 2*s*A := by
  have hx := radius_pos x
  rw [angle_root, inv_mul_eq_div, div_lt_iff₀ hτ, div_lt_iff₀ hx] at h
  have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ hA).mp hr) (mul_pos hs hτ).le
  refine h.le.trans (hu.trans_eq ?_)
  field_simp

private def tail (A τ : ℝ) :=
  ∑ x : μ.indices with 2/τ < radius x.val / A, derivativeWeight i A μ x

private theorem lower_le (hA : 0 < A) (hτ : 0 < τ) {s : ℝ} (hs : 0 < s) :
    (angularLaw i μ hA : Measure ℝ) (lowerAngle τ s) ≤
      ENNReal.ofReal (cdf i μ A (2*s*A) + tail i μ A τ) := by
  rw [angular_lower]
  apply ENNReal.ofReal_le_ofReal
  unfold cdf tail
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hw := weight_nonneg i μ hA x
  by_cases hr : 2/τ < radius x.val / A
  · rw [ite_eq_left hr]
    split_ifs <;> linarith
  rw [ite_eq_right hr, add_zero]
  split
  · rename_i hx
    rw [ite_eq_left (angle_implies _ hA hτ hs hx (le_of_not_gt hr))]
  split <;> exact (by linarith)

private theorem cdf_dominates (hA : 0 < A) (τ : ℝ) :
    1 - tail i μ A τ ≤ cdf i μ A (2/τ*A) := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : μ.indices => x.val.b ≤ 2 / τ * A) (derivativeWeight i A μ)
  rw [derivativeWeight_total i hA] at h
  rw [sub_le_iff_le_add, ← h]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · refine Finset.monotone_filter_right _ (fun x _ hx => ?_)
    have hsq : radius x ^ 2 = x.val.a^2 + x.val.b^2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hb := radius_pos x
    have hbx : x.val.b ≤ radius x := by nlinarith [sq_nonneg x.val.a]
    exact (lt_div_iff₀ hA).mpr ((lt_of_not_ge hx).trans_le hbx)
  exact fun x _ _ => weight_nonneg i μ hA x

variable {μs : ℕ → FinitePrior Alt} {a : ℕ → ℝ} {m : ℕ → ℕ}

private theorem tail_tendsto (hτ : 0 < τ) (ha : Tendsto a atTop atTop)
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) : Tendsto (fun j => tail i (μs j) (a j) τ) atTop (𝓝 0) := by
  have hδ : 0 < 1/τ := by positivity
  have hh := Real.tendsto_exp_atBot.comp
    (((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp ha).const_mul_atTop_of_neg
      (show -(τ*(1/τ)^2/4) < 0 by exact neg_neg_of_pos (by positivity)))
  refine Tendsto.squeeze' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [ha.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    exact Finset.sum_nonneg fun x _ => weight_nonneg i _ hj _
  filter_upwards [hN, ha.eventually (concentration i hτ hδ)] with j hn hc
  apply hc _ hn
  intro x hx
  have hq := (Finset.mem_filter.mp hx).2
  apply le_trans _ (le_abs_self _)
  linarith [show 2 / τ = 1/τ + 1/τ by ring]

private theorem angular_upper (hτ : 0 < τ) (hM : 0 < M)
    (ha : Tendsto a atTop atTop) (hp : ∀ j, 0 < a j)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν))
    {ε : ℝ} (hε : 0 < ε) (hb : ∀ j, ε*a j ≤ 2^m j) (s : ℝ) (hs : 0 < s) :
    (ν : Measure ℝ).real (lowerAngle τ s) ≤
      (K τ M * (ε⁻¹)^M * (2:ℝ)^M) * s^M := by
  have hopen : IsOpen (lowerAngle τ s) :=
    isOpen_lt (show Continuous (fun v : ℝ => τ⁻¹ * Real.sqrt (1-v)) by fun_prop)
      continuous_const
  have hn := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hopen
  let C := K τ M * (ε⁻¹)^M * (2*s)^M
  have hcv : Tendsto (fun j => ENNReal.ofReal (C + tail i (μs j) (a j) τ))
      atTop (𝓝 (ENNReal.ofReal C)) := by
    simpa only [add_zero] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := C)).add (tail_tendsto i hτ ha hN))
  have hb' : (ν : Measure ℝ) (lowerAngle τ s) ≤ ENNReal.ofReal C := by
    refine hn.trans (le_trans ?_ hcv.liminf_eq.le)
    refine liminf_le_liminf ?_
    filter_upwards [(ha.const_mul_atTop (show 0 < 2*s by positivity)).eventually
      (eventually_ge_atTop 1)] with j hj
    refine (lower_le i _ (hp j) hτ hs).trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl))
    exact upper_when_large i _ (hp j) hτ hM (hm j) hj hε (hb j)
  have hc : 0 ≤ C := by have h := K_pos τ M; unfold C; positivity
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
  rw [ENNReal.toReal_ofReal hc] at ht
  refine ht.trans_eq ?_
  rw [show C = K τ M * (ε⁻¹)^M * (2*s)^M from rfl, Real.mul_rpow (by norm_num) hs.le]
  ring

/-- Appendix D.2. The dyadic maximizing scale is o(A). This uses the
angular weak limit and identity of `eq:angulartransform`; the bound on
the lower tail passes to the weak limit by the open-set inequality. -/
theorem small_ratio (hτ : 0 < τ) (hM : 3 < M)
    (ha : Tendsto a atTop atTop) (hp : ∀ j, 0 < a j)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) {ν : ProbabilityMeasure ℝ}
    (hl : Tendsto (fun j => angularLaw i (μs j) (hp j)) atTop (𝓝 ν))
    (η : Measure ℝ) [IsProbabilityMeasure η] {C L : ℝ} (hC : 1 < C)
    (hs : ∀ᵐ v ∂η, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x, (∫ v, angularIntegrand C x v ∂η) = 0)
    (hL : 0 ≤ L) (hdom : ∀ S : Set ℝ, MeasurableSet S → η.real S ≤ L * (ν : Measure ℝ).real S) :
    Tendsto (fun j => (2:ℝ)^m j / a j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun j =>
    hz.trans (div_pos (by positivity) (hp j)), fun ε hε => ?_⟩
  by_contra h
  obtain ⟨p,hp',hb⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  have he (j : ℕ) : ε * a (p j) ≤ 2^m (p j) :=
    (le_div_iff₀ (hp (p j))).mp (le_of_not_gt (hb j))
  apply angular_tail_obstruction η (ν : Measure ℝ) (K := K τ M * (ε⁻¹)^M * (2:ℝ)^M)
    hC hτ hM hs hzero hL hdom
  exact angular_upper i hτ (by linarith : 0 < M) (ha.comp hp'.tendsto_atTop)
    (fun j => hp (p j)) (fun j => hm (p j)) (hp'.tendsto_atTop.eventually hN)
    (hl.comp hp'.tendsto_atTop) hε he

/-- `eq:scale-growth`. Concentration gives an explicit polynomial bound on 1/h_A
without first needing to show that B is o(A). -/
theorem inverse_mass (hτ : 0 < τ) (hM : 0 < M)
    (ha : Tendsto a atTop atTop)
    (hm : ∀ l, Best i (μs l) (a l) τ M (m l))
    (hN : ∀ᶠ j in atTop, Z τ (μs j) * Real.exp (a j ^ 2 / (2*τ)) / a j ^ (k+4) ≤
      N i (a j) (μs j)) :
    ∀ᶠ l in atTop, (mass i (μs l) (a l) τ (2^m l))⁻¹ ≤
      (2 * K τ M * (2/τ)^M) * (a l / 2^m l)^M := by
  filter_upwards [ha.eventually (eventually_gt_atTop 0),
    (ha.const_mul_atTop (show 0 < 2/τ by positivity)).eventually (eventually_ge_atTop 1),
    (tail_tendsto i hτ ha hN).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with l hA hR ht
  let B : ℝ := 2^m l
  have hB : 0 < B := by unfold B; positivity
  have hb := cdf_bound i _ hA hτ hM (hm l) hR
  have hhalf := (cdf_dominates i (μs l) hA τ).trans hb
  have he : (2/τ*a l / B)^M = (2/τ)^M * (a l / B)^M := by
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  change 1 - tail i (μs l) (a l) τ ≤ K τ M * (2/τ*a l / B)^M *
    mass i (μs l) (a l) τ B at hhalf
  rw [he] at hhalf
  rw [inv_eq_one_div, div_le_iff₀ (mass_pos i _ hA τ _)]
  change 1 ≤ (2 * K τ M * (2/τ)^M) * (a l / B)^M * mass i (μs l) (a l) τ B
  linarith

end CLRT.Nuisance
