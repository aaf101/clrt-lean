module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CLRT.GaussianLimit
open Set Filter Metric
open scoped Topology

variable {D : Set (ℂ × ℂ)}

/-- The compact bounds after summing the Gaussian tails in Appendix D.3. -/
def CompactBounds (F : ℕ → ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ x ∈ K, ‖F n x‖ ≤ M

variable {F : ℕ → ℂ × ℂ → ℂ}

private lemma centered_map {E G : Type*} [MetricSpace E] [NormedAddCommGroup G]
    {x : E} {r M : ℝ} {f : E → G} (hr : 0 < r) (h : ∀ z ∈ ball x r, ‖f z‖ ≤ M) :
    MapsTo f (ball x r) (closedBall (f x) (M + M)) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (h z hz) (h x (mem_ball_self hr)))

private lemma equi (hD : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (F n) D)
    (hb : CompactBounds F D) : Equicontinuous (fun n (x : D) => F n x) := by
  intro x
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds x.property)
  obtain ⟨M, hM⟩ := hb _ hsub (isCompact_closedBall _ _)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hc : Tendsto (fun y : D => (M + M) / r * dist y.val x.val) (𝓝 x) (𝓝 0) := by
    have ht : Continuous (fun y : D => (M + M) / r * dist y.val x.val) := by fun_prop
    simpa using ht.tendsto x
  filter_upwards [hc.eventually (gt_mem_nhds hε),
    (continuous_subtypeVal.tendsto x) (ball_mem_nhds _ hr)] with y hy hyr n
  rw [dist_comm]
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((hd n).mono (ball_subset_closedBall.trans hsub))
    (centered_map hr (fun z hz => hM n z (ball_subset_closedBall hz))) hyr).trans_lt hy

private lemma extract (hD : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (F n) D)
    (hb : CompactBounds F D) :
    ∃ (p : ℕ → ℕ) (V : ℂ × ℂ → ℂ), StrictMono p ∧
      TendstoLocallyUniformlyOn (F ∘ p) V atTop D := by
  let _ := hD.locallyCompactSpace
  let B : ℕ → C(↥D, ℂ) := fun n => ⟨D.domRestrict (F n), (hd n).continuousOn.domRestrict⟩
  have he : Equicontinuous (ContinuousMap.toFun ∘ (Subtype.val : range B → C(↥D, ℂ))) := by
    choose j hj using (fun v : range B => show ∃ n, B n = v.val from v.property)
    have hj' : ContinuousMap.toFun ∘ (Subtype.val : range B → C(↥D, ℂ)) =
        (fun n (x : D) => F n x) ∘ j := by
      funext v
      change v.val.toFun = (B (j v)).toFun
      rw [hj v]
    rw [hj']
    exact (equi hD hd hb).comp j
  have hc : IsCompact (closure (range B)) := by
    have : T2Space (UniformOnFun ↥D ℂ {K | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering sUnion_isCompact_eq_univ
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ContinuousMap.toFun) (𝔖 := {K | IsCompact K}) (fun _ h => h)
      (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding)
      (fun K _ => he.equicontinuousOn K) ?_
    intro _ _ x _
    obtain ⟨M, hM⟩ := hb {x.val} (singleton_subset_iff.mpr x.property) isCompact_singleton
    refine ⟨_, isCompact_closedBall 0 M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hM n _ (mem_singleton x.val)
  obtain ⟨g, _, p, hp, hg⟩ := hc.tendsto_subseq (x := B) (fun n => subset_closure (mem_range_self n))
  refine ⟨p, Function.extend Subtype.val g 0, hp, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
    Function.extend_comp Subtype.val_injective]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {W : ℕ → ℂ × ℂ → G} {V : ℂ × ℂ → G}

private lemma derivative_cauchy (hD : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (W n) D)
    (hv : TendstoLocallyUniformlyOn W V atTop D)
    (K : Set (ℂ × ℂ)) (hs : K ⊆ D) (hk : IsCompact K) :
    UniformCauchySeqOn (fderiv ℂ ∘ W) atTop K := by
  obtain ⟨r, hr, hsub⟩ := hk.exists_cthickening_subset_open hD hs
  have hc := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hv _
    hsub hk.cthickening).uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε * r / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn x hx
  have hb := ball_subset_closedBall.trans (closedBall_subset_cthickening hx r)
  have he : ∀ z ∈ ball x r, ‖(W m - W n) z‖ ≤ ε * r / 4 := by
    intro z hz
    rw [Pi.sub_apply, ← dist_eq_norm]
    exact (hN m hm n hn z (hb hz)).le
  have hdx := hD.mem_nhds (hs hx)
  rw [dist_eq_norm, Function.comp_apply, Function.comp_apply,
    ← fderiv_sub ((hd m).differentiableAt hdx) ((hd n).differentiableAt hdx)]
  refine (Complex.norm_fderiv_le_div_of_mapsTo_ball
    (((hd m).sub (hd n)).mono (hb.trans hsub)) (centered_map hr he) hr).trans_lt ?_
  rw [div_lt_iff₀ hr]
  linarith [mul_pos hε hr]

private lemma derivative_limit [CompleteSpace G]
    (hD : IsOpen D) (hd : ∀ n, DifferentiableOn ℂ (W n) D)
    (hv : TendstoLocallyUniformlyOn W V atTop D) :
    DifferentiableOn ℂ V D ∧
      TendstoLocallyUniformlyOn (fderiv ℂ ∘ W) (fderiv ℂ V) atTop D := by
  let L := fun x => atTop.limUnder (fun n => fderiv ℂ (W n) x)
  have hl : TendstoLocallyUniformlyOn (fderiv ℂ ∘ W) L atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hD]
    intro K hs hk
    have hc := derivative_cauchy hD hd hv K hs hk
    refine hc.tendstoUniformlyOn_of_tendsto (fun x hx => ?_)
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hx))
  have hf : ∀ x ∈ D, HasFDerivAt V (L x) x := fun _ hx =>
    hasFDerivAt_of_tendsto_locally_uniformly_on' hD hl hd (fun _ => hv.tendsto_at) hx
  exact ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
    hl.congr_right (fun x hx => (hf x hx).fderiv.symm)⟩

/-- Iterated directional derivatives, with the first entry differentiated last.
The directions `(1,0)` and `(0,1)` give the two coordinate derivatives in
`eq:gaussian-transform`. -/
def partials : List (ℂ × ℂ) → (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ
  | [], f => f
  | v :: vs, f => fun z => fderiv ℂ (partials vs f) z v

private lemma partials_analytic {f : ℂ × ℂ → ℂ} (h : AnalyticOnNhd ℂ f D)
    (vs : List (ℂ × ℂ)) : AnalyticOnNhd ℂ (partials vs f) D := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    intro z hz
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ih.fderiv z hz)

private lemma partials_limit {f : ℂ × ℂ → ℂ} (hD : IsOpen D)
    (ha : ∀ n, AnalyticOnNhd ℂ (F n) D) (hv : TendstoLocallyUniformlyOn F f atTop D)
    (vs : List (ℂ × ℂ)) :
    TendstoLocallyUniformlyOn (fun n => partials vs (F n)) (partials vs f) atTop D := by
  induction vs with
  | nil => exact hv
  | cons v vs ih =>
    have hl := (derivative_limit hD
      (fun n => (partials_analytic (ha n) vs).differentiableOn) ih).2
    exact (ContinuousLinearMap.apply ℂ ℂ v).uniformContinuous.comp_tendstoLocallyUniformlyOn hl

/-- The two-variable domain of the Gaussian transform in Appendix D.3. -/
def domain : Set (ℂ × ℂ) := {z | 0 < z.1.re}

private lemma open_domain : IsOpen domain :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)

/-- A finite-support Gaussian average. The weights include the factor `1/h_A`,
and each `u i` is the rescaled signal `b/B`. -/
def average (τ : ℝ) (s : Finset ℕ) (w u : ℕ → ℝ) (z : ℂ × ℂ) : ℂ :=
  ∑ i ∈ s, (w i : ℂ) * Complex.exp (-(τ * z.1) * (u i : ℂ)^2 / 2) *
    Complex.cos (Complex.sqrt (τ * z.1) * z.2 * (u i : ℂ))

private lemma average_analytic {τ : ℝ} (hτ : 0 < τ) (s : Finset ℕ) (w u : ℕ → ℝ) :
    AnalyticOnNhd ℂ (average τ s w u) domain := by
  intro z hz
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => (τ : ℂ) * p.1) z :=
    analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)
  have hy : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) z :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z
  have hs : (τ : ℂ) * z.1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simpa using mul_pos hτ (show 0 < z.1.re from hz)))
  have hr := (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hs).comp_of_eq ht rfl
  unfold average
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (analyticAt_const.mul (ht.neg.mul (analyticAt_const (v := (u i : ℂ)^2))).div_const.cexp).mul
    (Complex.analyticAt_cos.comp ((hr.mul hy).mul (analyticAt_const (v := (u i : ℂ)))))

private lemma average_even (τ : ℝ) (s : Finset ℕ) (w u : ℕ → ℝ) (t y : ℂ) :
    average τ s w u (t, -y) = average τ s w u (t, y) := by
  simp only [average, mul_neg, neg_mul, Complex.cos_neg]

/-- Appendix D.3, `eq:gaussian-transform`. From the compact bound on the normalized finite sums,
obtain one subsequence on which the averages and every iterated partial derivative
converge locally uniformly. The limit is holomorphic, normalized and even. -/
theorem gaussian_subsequence {τ : ℝ} (hτ : 0 < τ) (s : ℕ → Finset ℕ)
    (w u : ℕ → ℕ → ℝ)
    (hb : CompactBounds (fun n => average τ (s n) (w n) (u n)) domain)
    (hn : ∀ n, average τ (s n) (w n) (u n) (1, 0) = 1) :
    ∃ (p : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧ DifferentiableOn ℂ f domain ∧
      f (1, 0) = 1 ∧ (∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)) ∧
      ∀ vs : List (ℂ × ℂ), TendstoLocallyUniformlyOn
        (fun n => partials vs (average τ (s (p n)) (w (p n)) (u (p n))))
        (partials vs f) atTop domain := by
  let A := fun n => average τ (s n) (w n) (u n)
  have ha : ∀ n, AnalyticOnNhd ℂ (A n) domain := fun _ => average_analytic hτ _ _ _
  obtain ⟨p, f, hp, hv⟩ := extract open_domain (fun n => (ha n).differentiableOn) hb
  have hd := (derivative_limit open_domain (fun n => (ha (p n)).differentiableOn) hv).1
  refine ⟨p, f, hp, hd, ?_, ?_, partials_limit open_domain (fun n => ha (p n)) hv⟩
  · have h := hv.tendsto_at (show ((1, 0) : ℂ × ℂ) ∈ domain by simp [domain])
    simp only [Function.comp_apply, A, hn] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro t ht y
    have h := hv.tendsto_at (show (t, -y) ∈ domain from ht)
    simp only [Function.comp_apply, A, average_even] at h
    exact tendsto_nhds_unique h (hv.tendsto_at (show (t, y) ∈ domain from ht))

/-- The differential equation in `eq:gaussian-transform`. -/
def SatisfiesPDE (f : ℂ × ℂ → ℂ) : Prop :=
  ∀ z ∈ domain, z.1 * partials [(1, 0)] f z =
    (partials [(0, 1), (0, 1)] f z + z.2 * partials [(0, 1)] f z) / 2

/-- Passing the differential equation in `eq:gaussian-transform` through the
same subsequence that converges together with its derivatives. -/
theorem pde_limit {f : ℂ × ℂ → ℂ}
    (hv : ∀ vs, TendstoLocallyUniformlyOn (fun n => partials vs (F n))
      (partials vs f) atTop domain)
    (hp : ∀ n, SatisfiesPDE (F n)) : SatisfiesPDE f := by
  intro z hz
  have ht := ((hv [(1, 0)]).tendsto_at hz).const_mul z.1
  have hy := ((hv [(0, 1)]).tendsto_at hz).const_mul z.2
  have hyy := (hv [(0, 1), (0, 1)]).tendsto_at hz
  exact tendsto_nhds_unique_of_eventuallyEq ht ((hyy.add hy).div_const 2)
    (Eventually.of_forall (fun n => hp n z hz))

/-- `eq:gaussian-transform`. Vanishing for a short interval of positive real times
extends to both boundary points at every time in the right half plane. -/
theorem extend_boundary {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f domain)
    (he : ∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (h0 : ∀ t ∈ Ioo (0 : ℝ) r, f (t, c) = 0) :
    ∀ t : ℂ, 0 < t.re → f (t, c) = 0 ∧ f (t, -c) = 0 := by
  let U := {t : ℂ | 0 < t.re}
  have hd : DifferentiableOn ℂ (fun t => f (t, c)) U :=
    hf.comp (differentiableOn_id.prodMk (differentiableOn_const c)) (fun _ ht => ht)
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 0
  obtain ⟨a, ha, ha'⟩ := exists_between hr
  have haU : (a : ℂ) ∈ U := ha
  have ht : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne hx
  have hz : EqOn (fun t => f (t, c)) (fun _ => 0) U := by
    refine (hd.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      hc.isPreconnected haU (ht.frequently (Eventually.frequently ?_))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha ha')] with t h
    exact h0 t h
  intro t h
  exact ⟨hz h, (he t h c).trans (hz h)⟩

end CLRT.GaussianLimit
