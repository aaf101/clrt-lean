module

public import CLRT.SingularityGrowth
public import CLRT.SingularityIntegral
public import CLRT.SingularityLocal

/-!
# Continuing a convergent integral through a real point

The equality to an analytic function on the left gives the signed
coefficient integrals at a nearby center. Their absolute integrals then
control a disk reaching strictly beyond the original endpoint.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Ω → ℂ → ℂ} {G : ℂ → ℂ} {x y r b M : ℝ}

private theorem analytic_coefficients (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ)
    (hr : 0 < r) (ha : ∀ p, AnalyticOnNhd ℂ (F p) (closedBall (x:ℂ) r))
    {B : Ω → ℝ} (hi : Integrable B μ)
    (hb : ∀ p, ∀ z ∈ closedBall (x:ℂ) r, ‖F p z‖ ≤ B p)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 x, (∫ p, F p t ∂μ) = G t) (j : ℕ) :
    Integrable (fun p => coeff (F p) x j) μ ∧
      (∫ p, coeff (F p) x j ∂μ) = coeff G x j := by
  have hf : AnalyticAt ℂ (fun z => ∫ p, F p z ∂μ) (x:ℂ) := by
    refine analytic_integral_on (F := fun z p => F p z) isOpen_ball hm
      (fun p => (ha p).differentiableOn.mono ball_subset_closedBall)
      ?_ _ (mem_ball_self hr)
    exact fun z hz => ⟨B,hi,ball (x:ℂ) r,isOpen_ball.mem_nhds hz,
      ae_of_all _ fun p w hw => hb p w (ball_subset_closedBall hw)⟩
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => fun he => h (Complex.ofReal_injective he))
  have heq : (fun z => ∫ p, F p z ∂μ) =ᶠ[𝓝 (x:ℂ)] G := (hf.frequently_eq_iff_eventually_eq hg).mp (ht.frequently
    ((he.filter_mono nhdsWithin_le_nhds).frequently))
  obtain ⟨hj,hj'⟩ := coeff_integral F hm hr ha hi hb j
  exact ⟨hj,hj'.trans (by rw [coeff,coeff,heq.iteratedDeriv_eq j])⟩


private theorem right_bound {h g : ℂ → ℂ} {P δ : ℝ} (hc : Control g h P x r b M)
    (hM : 0 < M) (hxy : x < y) (hy : y-x ≤ r)
    (hd : 0 < δ) (hdr : δ ≤ r) (hδ : M*δ ≤ b*(y-x))
    (z : ℂ) (hz : z ∈ closedBall (x:ℂ) δ) :
    ‖g z‖ ≤ ‖g y‖ := by
  have hsub := closedBall_subset_closedBall (x := (x:ℂ)) hdr
  have hi (t : ℝ) (ht : t ∈ Icc x y) : (t:ℂ) ∈ closedBall (x:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2,hy]
  have h₁ := complex_growth hc.pos hM hd (hc.analytic.mono hsub)
    (fun w hw => hc.deriv_eq w (hsub hw)) (fun w hw => hc.bound w (hsub hw)) z hz
  have h₂ := real_growth hc.pos hxy.le (fun t ht => hc.analytic _ (hi t ht))
    (fun t ht => hc.real_pos _ (hi t ht)) (fun t ht => hc.deriv_eq _ (hi t ht))
    (fun t ht => hc.slope _ (hi t ht))
  refine h₁.trans (le_trans ?_ h₂)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hδ hc.pos.le])) (norm_nonneg _)


private theorem coefficients_from_right
    (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ)
    (hc : ∀ p, ∃ h P, Control (F p) h P x r b M)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 x, (∫ p, F p t ∂μ) = G t)
    (hxy : x < y) (hy : y-x ≤ r) (hi : Integrable (fun p => F p y) μ)
    (j : ℕ) : Integrable (fun p => coeff (F p) x j) μ ∧
      (∫ p, coeff (F p) x j ∂μ) = coeff G x j := by
  let δ := min r (b*(y-x)/M)
  have hd : 0 < δ := lt_min hr (div_pos (mul_pos hb (sub_pos.mpr hxy)) hM)
  have hdr : δ ≤ r := min_le_left _ _
  have hδ : M*δ ≤ b*(y-x) := (le_div_iff₀' hM).mp (min_le_right _ _)
  choose h P hh using hc
  exact analytic_coefficients hm hd
    (fun p => (hh p).analytic.mono (closedBall_subset_closedBall hdr))
    hi.norm (fun p => right_bound (hh p) hM hxy hy hd hdr hδ) hg he j


/-- `lem:singularity`. The disk here has a radius independent of the
distance y−x to the point of domination. The sum is known to be analytic
on a larger disk. Agreement is needed only for real arguments near x. -/
theorem uniform_disk (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ d ∈ Ioc (0:ℝ) r, ∀ {x y : ℝ} {G : ℂ → ℂ} {F : Ω → ℂ → ℂ},
      (∀ z, AEStronglyMeasurable (fun p => F p z) μ) →
      (∀ p, ∃ h P, Control (F p) h P x r b M) →
      AnalyticOnNhd ℂ G (closedBall (x:ℂ) r) →
      (∀ᶠ t : ℝ in 𝓝 x, (∫ p, F p t ∂μ) = G t) →
      x < y → y-x ≤ r → Integrable (fun p => F p x) μ → Integrable (fun p => F p y) μ →
      ∀ z ∈ ball (x:ℂ) d, Integrable (fun p => F p z) μ ∧ (∫ p, F p z ∂μ) = G z := by
  obtain ⟨L,hL,h⟩ := negative_cost hr hb hM
  let d := min r (1/L)
  have hd : d ≤ r := min_le_left _ _
  refine ⟨d,⟨lt_min hr (by positivity),hd⟩,?_⟩
  intro x y G F hm hc hg he hxy hy hx hi z hz
  obtain ⟨A,hA⟩ := (isCompact_closedBall (x:ℂ) r).exists_bound_of_continuousOn hg.continuousOn
  have hi' := coefficients_from_right hr hb hM hm hc
    (hg _ (mem_closedBall_self hr.le)) he hxy hy hi
  choose H P hh using hc
  have hl : ‖z-(x:ℂ)‖ * L < 1 := by
    rw [mem_ball,dist_eq_norm] at hz
    exact (lt_div_iff₀ hL).mp (hz.trans_le (min_le_right _ _))
  refine recover_integral (A := 2) hr hg hA (fun p => (hh p).analytic) hm hi'
    hx.norm hL ?_ (ball_subset_ball hd hz) hl
  intro j p
  have ht := hh p
  exact h ht (complex_growth ht.pos hM hr ht.analytic ht.deriv_eq ht.bound) j


/-- Appendix `sec:logproof`, `lem:singularity`. A controlled family
of kernels with a common analytic continuation of its integral on
the left converges on a full complex neighborhood of the endpoint. -/
theorem continuation (hr : 0 < r) (hb : 0 < b) (hM : 0 < M)
    (hm : ∀ z, AEStronglyMeasurable (fun p => F p z) μ)
    (hc : ∀ p, ∃ h P, Control (F p) h P x r b M)
    (hg : AnalyticAt ℂ G (x:ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝[<] x, Integrable (fun p => F p t) μ ∧ (∫ p, F p t ∂μ) = G t) :
    ∀ᶠ z in 𝓝 (x:ℂ), Integrable (fun p => F p z) μ ∧ (∫ p, F p z ∂μ) = G z := by
  obtain ⟨s,hs,hsG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg.eventually_analyticAt
  let R := min r s / 2
  have hR : 0 < R := by unfold R; positivity
  have hRr : 2*R ≤ r := by unfold R; linarith only [min_le_left r s]
  have hRs : 2*R ≤ s := by unfold R; linarith only [min_le_right r s]
  obtain ⟨d,⟨hd,hdR⟩,hu⟩ := uniform_disk (μ := μ) hR hb hM
  obtain ⟨l,hl,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨t,ht,htx⟩ := exists_between (max_lt (mem_Iio.mp hl)
    (show x-d < x by linarith))
  obtain ⟨y,hty,hy⟩ := exists_between htx
  obtain ⟨hlt,hxt⟩ := max_lt_iff.mp ht
  have hd' : |t-x| < d := by rw [abs_lt]; constructor <;> linarith
  have hi : closedBall (t:ℂ) R ⊆ closedBall (x:ℂ) s := by
    apply closedBall_subset_closedBall'
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hd',hdR,hRs]
  have ht' : ∀ p, ∃ h P, Control (F p) h P t R b M := by
    intro p
    obtain ⟨h,P,hp⟩ := hc p
    exact ⟨h,P,hp.shift (by linarith only [hd',hdR,hRr])⟩
  have htG : AnalyticOnNhd ℂ G (closedBall (t:ℂ) R) := fun _ h => hsG (hi h)
  have he' : ∀ᶠ w : ℝ in 𝓝 t, (∫ p, F p w ∂μ) = G w := by
    filter_upwards [Ioo_mem_nhds hlt htx] with w hw
    exact (hI hw).2
  have hx : (x:ℂ) ∈ ball (t:ℂ) d := by
    rwa [mem_ball,dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact hu hm ht' htG he' hty (by linarith) (hI ⟨hlt,htx⟩).1
    (hI ⟨hlt.trans hty,hy⟩).1 z hz

end CLRT.Singularity

