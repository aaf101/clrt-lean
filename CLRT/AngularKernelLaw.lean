module

public import CLRT.AngularKernel
public import CLRT.Tight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace CLRT.Scale

variable {k : ℕ}

/-- The actual uniformity statement needed before integrating `eq:angulartransform`.
The radial tolerance δ is chosen independently of n and x. -/
theorem J_near_uniform (i : Fin k) {A : ℕ → ℝ} {ρ : ℝ} {c d g : ℕ → ℂ} {c₀ d₀ g₀ : ℂ}
    (hρ : 0 < ρ) (hA : Tendsto A atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hg : Tendsto g atTop (𝓝 g₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x : Alt, |radius x / A n - ρ| < δ →
      ‖J i (A n) (d n/(A n:ℂ)^2) (c n) (g n/A n) x -
        angularKernel ρ c₀ d₀ g₀ (angle x)‖ < ε := by
  by_contra! he
  have hh (m : ℕ) : ∃ n ≥ m, ∃ x : Alt, |radius x / A n - ρ| < 1/((m:ℝ)+1) ∧
      ε ≤ ‖J i (A n) (d n/(A n:ℂ)^2) (c n) (g n/A n) x -
        angularKernel ρ c₀ d₀ g₀ (angle x)‖ := by
    obtain ⟨n,hn,h⟩ := ((he (1/((m:ℝ)+1)) (by positivity)).and_eventually
      (eventually_ge_atTop m)).exists
    exact ⟨n,h,hn⟩
  choose n hn x hx hbad using hh
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hR : Tendsto (fun m => radius (x m) / A (n m)) atTop (𝓝 ρ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
      (fun m => (Real.dist_eq _ _).trans_le (hx m).le)
  have hh' : ∀ m, angle (x m) ∈ Icc (0:ℝ) 1 :=
    fun m => Ioc_subset_Icc_self (angle_mem _)
  obtain ⟨v,hv,e,he',hv'⟩ := isCompact_Icc.tendsto_subseq hh'
  have h₁ := J_angular_limit i (x := x ∘ e) hρ (hA.comp (hn'.comp he'.tendsto_atTop))
    (hR.comp he'.tendsto_atTop) hv' (hc.comp (hn'.comp he'.tendsto_atTop))
    (hd.comp (hn'.comp he'.tendsto_atTop)) (hg.comp (hn'.comp he'.tendsto_atTop))
  have h₂ := (angular_continuous ρ c₀ d₀ g₀ v hv).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv',Eventually.of_forall fun m => hh' (e m)⟩)
  have h₃ := (h₁.sub h₂).norm
  rw [sub_self, norm_zero] at h₃
  obtain ⟨m,hm⟩ := (h₃.eventually (gt_mem_nhds hε)).exists
  exact (hbad (e m)).not_gt hm

theorem derivativeWeight_nonneg (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt)
    (x : μ.indices) : 0 ≤ derivativeWeight i A μ x :=
  div_nonneg (mul_nonneg (μ.nonneg x)
    (sphereF_deriv_pos i (sq_pos_of_pos (mul_pos hA (radius_pos x)))).le) (N_pos i hA μ).le

abbrev Angle := Icc (0:ℝ) 1

def anglePoint (x : Alt) : Angle := ⟨angle x, Ioc_subset_Icc_self (angle_mem x)⟩

/-- The angular distribution under the normalized derivative weights in `eq:J`. -/
def angularLaw (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt) :
    ProbabilityMeasure Angle :=
  ⟨∑ x : μ.indices, ENNReal.ofReal (derivativeWeight i A μ x) • Measure.dirac (anglePoint x), by
    constructor
    simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => derivativeWeight_nonneg i hA μ x),
      derivativeWeight_total i hA, ENNReal.ofReal_one]⟩

theorem angularLaw_integral (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt)
    (f : Angle → ℂ) :
    ∫ v, f v ∂(angularLaw i hA μ : Measure Angle) =
      ∑ x : μ.indices, (derivativeWeight i A μ x : ℂ) * f (anglePoint x) := by
  have hi : Integrable f (angularLaw i hA μ : Measure Angle) :=
    integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine (integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (derivativeWeight_nonneg i hA μ x), Complex.real_smul]

/-- Existence of the subsequence in the first sentence of Appendix D.1,
`sec:angles`, without any moment condition on the parameters. -/
theorem angularLaw_subseq (i : Fin k) {A : ℕ → ℝ} (hA : ∀ n, 0 < A n)
    (μ : ℕ → FinitePrior Alt) :
    ∃ ν : ProbabilityMeasure Angle, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun n => angularLaw i (hA (j n)) (μ (j n))) atTop (𝓝 ν) := by
  obtain ⟨ν,_,j,hj,hl⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (angularLaw i (hA n) (μ n)))
  exact ⟨ν,j,hj,hl⟩

private theorem split_error {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    {p : ι → ℝ} {f g : ι → ℂ} {C ε u v : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hg : ∀ x, ‖g x‖ ≤ C)
    (hn : ∀ x, ¬ P x → ‖f x - g x‖ < ε)
    (hu : ∑ x with P x, p x ≤ u) (hv : ∑ x with P x, p x * ‖f x‖ ≤ v) :
    dist (∑ x, (p x : ℂ) * g x) (∑ x, (p x : ℂ) * f x) ≤ v + u*C + ε := by
  rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp _)]
  rw [← Finset.sum_filter_add_sum_filter_not _ P]
  apply add_le_add
  · refine le_trans (Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (hg x))) (hp x))) ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact add_le_add hv (mul_le_mul_of_nonneg_right hu hC)
  · refine le_trans (Finset.sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (hn x (Finset.mem_filter.mp hx).2).le (hp x))) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hε ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ => hp x)).trans_eq ht)

private theorem small_parameters {A : ℕ → ℝ} {c d g : ℕ → ℂ} {c₀ d₀ g₀ : ℂ}
    (hA : Tendsto A atTop atTop) (hc : Tendsto c atTop (𝓝 c₀))
    (hd : Tendsto d atTop (𝓝 d₀)) (hg : Tendsto g atTop (𝓝 g₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ‖1-d n/(A n:ℂ)^2‖ ≤ 1+δ ∧ ‖d n/(A n:ℂ)^2‖ ≤ ‖c₀‖+1 ∧
      ‖c n‖ ≤ ‖c₀‖+1 ∧ ‖g n/(A n:ℂ)‖ ≤ ‖c₀‖+1 := by
  have hi := (tendsto_inv_atTop_zero.comp hA).ofReal
  simp only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] at hi
  have hw := hd.mul (hi.pow 2)
  have hr := hg.mul hi
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, inv_pow,
    ← div_eq_mul_inv] at hw hr
  have h := (hw.const_sub 1).norm
  simp only [sub_zero, norm_one] at h
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
    hw.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ‖c₀‖+1 by simp; positivity)),
    hc.norm.eventually (gt_mem_nhds (show ‖c₀‖ < ‖c₀‖+1 by linarith)),
    hr.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ‖c₀‖+1 by simp; positivity))]
      with n h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

private theorem exp_tail_zero {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => Real.exp (-b * (A n)^2)) atTop (𝓝 0) := by
  simp only [neg_mul, sq]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hA.atTop_mul_atTop₀ hA).const_mul_atTop hb)

/-- The average of `eq:J`, written directly as a finite derivative-weighted sum. -/
def Tavg (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) (w c r : ℂ) :=
  ∑ x : μ.indices, (derivativeWeight i A μ x : ℂ) * J i A w c r x

/-- Weak convergence of the angular laws implies convergence of the actual
kernel averages at the angular scale in `eq:angulartransform`. The proof
controls the unbounded kernel on the complementary radial band using
`J_tail` and retains the v = 0 contribution. -/
theorem angular_average (i : Fin k) {A : ℕ → ℝ} {τ : ℝ} {c d g : ℕ → ℂ} {c₀ d₀ g₀ : ℂ}
    {μ : ℕ → FinitePrior Alt} {ν : ProbabilityMeasure Angle}
    (hτ : 0 < τ) (hAp : ∀ n, 0 < A n) (hA : Tendsto A atTop atTop)
    (hN : ∀ᶠ n in atTop, Z τ (μ n) * Real.exp ((A n)^2 / (2*τ)) / (A n)^(k+4) ≤
      N i (A n) (μ n))
    (hν : Tendsto (fun n => angularLaw i (hAp n) (μ n)) atTop (𝓝 ν))
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => Tavg i (A n) (μ n) (d n/(A n:ℂ)^2) (c n) (g n/A n)) atTop
      (𝓝 (∫ v : Angle, angularKernel (1/τ) c₀ d₀ g₀ v ∂(ν : Measure Angle))) := by
  let f : Angle → ℂ := fun v => angularKernel (1/τ) c₀ d₀ g₀ v
  have hf : Continuous f := (angular_continuous _ _ _ _).comp_continuous
    continuous_subtypeVal (fun v => v.property)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hfm : ∀ v : Angle, ‖f v‖ ≤ C := fun v => (hM v (mem_univ _)).trans (le_max_right _ _)
  have hl := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le C hf hfm hν
  apply hl.congr_dist
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le dist_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hu⟩ := J_near_uniform i (show 0 < 1/τ by positivity)
    hA hc hd hg (half_pos hε)
  have h₁ := exp_tail_zero hA (show 0 < τ*δ^2/8 by positivity)
  have h₂ := exp_tail_zero hA (show 0 < τ*δ^2/4 by positivity)
  have h₃ := (h₁.add (h₂.mul_const C)).add_const (ε/2)
  rw [zero_mul,add_zero,zero_add] at h₃
  filter_upwards [hA.eventually (concentration i hτ hδ),
    hA.eventually (J_tail i hτ hδ (‖c₀‖+1)), hN, hu,
    small_parameters hA hc hd hg (margin_pos hτ hδ),
    h₃.eventually (gt_mem_nhds (half_lt_self hε))] with n hq hj hn he hp ht
  rw [angularLaw_integral, Tavg]
  let P (x : (μ n).indices) := δ ≤ |radius x / A n - 1/τ|
  refine lt_of_le_of_lt (split_error P hC (half_pos hε).le
    (derivativeWeight_nonneg i (hAp n) (μ n)) (derivativeWeight_total i (hAp n) (μ n))
    (fun x => hfm (anglePoint x)) (fun x hx => he x (lt_of_not_ge hx)) ?_ ?_) ht
  · exact hq _ hn _ fun _ hx => (Finset.mem_filter.mp hx).2
  · exact hj _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 _ hn _ fun _ hx => (Finset.mem_filter.mp hx).2

end CLRT.Scale
