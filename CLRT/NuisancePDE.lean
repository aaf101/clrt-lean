module

public import CLRT.NuisanceSequence

/-!
# Real differential equation for the normalized angular limit

Appendix D.3, `eq:gaussian-transform`. Restricting the holomorphic
Gaussian sums and their limit to real arguments identifies the three
derivatives used in the equation. They all converge on the same subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Nuisance
open Scale GaussianLimit

variable {k : ℕ} {τ t y A B : ℝ} {f : ℂ × ℂ → ℂ}

def realPart (f : ℂ × ℂ → ℂ) (t y : ℝ) : ℝ := (f (t,y)).re

variable (i : Fin k) (μ : FinitePrior Alt)

open scoped ComplexOrder in
/-- `eq:gaussian-transform`. The holomorphic finite sum is the complex
extension of the real Gaussian average with its actual finite weights. -/
theorem transform_real (A B : ℝ) (hτ : 0 < τ) (ht : 0 < t) (y : ℝ) :
    transform i μ A τ B (t,y) =
      ((gaussianAverage τ (fun x : μ.indices =>
          derivativeWeight i A μ x / mass i μ A τ B)
        (fun x => x.val.b / B) t y : ℝ) : ℂ) := by
  unfold transform gaussianAverage gaussianMode
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.ofReal_mul, Complex.sqrt_of_nonneg (by exact_mod_cast (mul_pos hτ ht).le)]
  rw [Complex.ofReal_re]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_pow, neg_mul, mul_assoc]

private theorem transform_analytic (A B : ℝ) (hτ : 0 < τ) :
    AnalyticOnNhd ℂ (transform i μ A τ B) domain := by
  intro z hz
  have hl : AnalyticAt ℂ (fun p : ℂ × ℂ => (τ : ℂ) * p.1) z :=
    analyticAt_const.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z)
  have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z
  have hs : (τ : ℂ) * z.1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simpa using mul_pos hτ (show 0 < z.1.re from hz)))
  have hr := (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hs).comp_of_eq hl rfl
  unfold transform
  refine Finset.analyticAt_fun_sum _ fun x _ => ?_
  let u : ℂ := ((x.val.b / B : ℝ) : ℂ)
  exact (analyticAt_const.mul (hl.neg.mul (analyticAt_const (v := u^2))).div_const.cexp).mul
    (Complex.analyticAt_cos.comp ((hr.mul hy).mul (analyticAt_const (v := u))))

private theorem openD : IsOpen domain :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)

private theorem time_deriv (hf : DifferentiableOn ℂ f domain)
    (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun v => realPart f v y) (partials [(1,0)] f (t,y)).re t := by
  have hd := hf.differentiableAt (openD.mem_nhds (show ((t,y) : ℂ × ℂ) ∈ domain from ht))
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (t:ℂ)
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) (t:ℂ) (y:ℂ)).hasDerivAt rfl).real_of_complex

private theorem space_deriv (hf : DifferentiableOn ℂ f domain)
    (ht : 0 < t) (y : ℝ) :
    HasDerivAt (realPart f t) (partials [(0,1)] f (t,y)).re y := by
  have hd := hf.differentiableAt (openD.mem_nhds (show ((t,y) : ℂ × ℂ) ∈ domain from ht))
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (y:ℂ)
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) (t:ℂ) (y:ℂ)).hasDerivAt rfl).real_of_complex

private theorem partial_analytic (hf : AnalyticOnNhd ℂ f domain) (v : ℂ × ℂ) :
    AnalyticOnNhd ℂ (partials [v] f) domain := by
  intro x hx
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf.fderiv x hx)

variable {F : ℕ → ℂ × ℂ → ℂ}

private theorem second_deriv (hf : DifferentiableOn ℂ f domain)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) domain)
    (hv : ∀ vs, TendstoLocallyUniformlyOn (fun n => partials vs (F n))
      (partials vs f) atTop domain) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (deriv (realPart f t)) (partials [(0,1),(0,1)] f (t,y)).re y := by
  have eq : deriv (realPart f t) = realPart (partials [(0,1)] f) t :=
    funext fun z => (space_deriv hf ht z).deriv
  rw [eq]
  let lift : ℝ → ℂ × ℂ := fun v => (t,v)
  have lim (vs : List (ℂ × ℂ)) : TendstoLocallyUniformlyOn
      (fun n => realPart (partials vs (F n)) t) (realPart (partials vs f) t) atTop univ := by
    exact Complex.reCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn
      ((hv vs).comp lift (fun _ _ => ht) (continuous_const.prodMk Complex.continuous_ofReal).continuousOn)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (lim [(0,1),(0,1)])
    (f := fun n => realPart (partials [(0,1)] (F n)) t) _ _ (mem_univ y)
  · exact Eventually.of_forall fun n z _ =>
      space_deriv (partial_analytic (hF n) (0,1)).differentiableOn ht z
  exact fun _ hx => (lim [(0,1)]).tendsto_at hx

private theorem transfer_pde {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (hτ : 0 < τ) (w u : ∀ n, J n → ℝ)
    (he : ∀ n t, 0 < t → ∀ y, realPart (F n) t y = gaussianAverage τ (w n) (u n) t y)
    (hf : DifferentiableOn ℂ f domain)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) domain)
    (hv : ∀ vs, TendstoLocallyUniformlyOn (fun n => partials vs (F n))
      (partials vs f) atTop domain) (ht : 0 < t) (y : ℝ) :
    t * deriv (fun v => realPart f v y) t =
      (deriv (deriv (realPart f t)) y + y * deriv (realPart f t) y) / 2 := by
  have lim (vs : List (ℂ × ℂ)) : Tendsto
      (fun n => (partials vs (F n) (t,y)).re) atTop (𝓝 (partials vs f (t,y)).re) :=
    (Complex.continuous_re.tendsto _).comp ((hv vs).tendsto_at ht)
  have hY (n : ℕ) : gaussianAverage τ (w n) (u n) t = realPart (F n) t :=
    funext fun y => (he n t ht y).symm
  refine gaussian_limit_pde hτ ht w u (realPart f) y ?_ ?_ ?_
  · rw [(time_deriv hf ht y).deriv]
    refine (lim [(1,0)]).congr' (Eventually.of_forall fun n => ?_)
    have heq : (fun v => realPart (F n) v y) =ᶠ[𝓝 t]
        (fun v => gaussianAverage τ (w n) (u n) v y) :=
      (lt_mem_nhds ht).mono fun v hv' => he n v hv' y
    exact (time_deriv (hF n).differentiableOn ht y).deriv.symm.trans heq.deriv_eq
  · rw [(space_deriv hf ht y).deriv]
    refine (lim [(0,1)]).congr' (Eventually.of_forall fun n => ?_)
    simp only [hY, (space_deriv (hF n).differentiableOn ht y).deriv]
  · rw [(second_deriv hf hF hv ht y).deriv]
    refine (lim [(0,1),(0,1)]).congr' (Eventually.of_forall fun n => ?_)
    have heq : deriv (realPart (F n) t) = realPart (partials [(0,1)] (F n)) t :=
      funext fun z => (space_deriv (hF n).differentiableOn ht z).deriv
    simp only [hY, heq]
    exact (space_deriv (partial_analytic (hF n) (0,1)).differentiableOn ht y).deriv.symm

/-- `eq:gaussian-transform`. Real-valuedness, regularity and the
evolution equation. Boundary values require the separate kernel comparison. -/
structure RealEvolution (g : ℂ × ℂ → ℂ) : Prop where
  real : ∀ t : ℝ, 0 < t → ∀ y : ℝ, (realPart g t y : ℂ) = g (t,y)
  analyticTime : ∀ y, AnalyticOnNhd ℝ (fun t => realPart g t y) (Ioi 0)
  analyticSpace : ∀ t, 0 < t → ∀ y, AnalyticAt ℝ (realPart g t) y
  continuous : ContinuousOn (fun p : ℝ × ℝ => realPart g p.1 p.2) {p | 0 < p.1}
  continuousTime : ContinuousOn
    (fun p : ℝ × ℝ => deriv (fun t => realPart g t p.2) p.1) {p | 0 < p.1}
  continuousSpace : ContinuousOn
    (fun p : ℝ × ℝ => deriv (realPart g p.1) p.2) {p | 0 < p.1}
  continuousSecond : ContinuousOn
    (fun p : ℝ × ℝ => deriv (deriv (realPart g p.1)) p.2) {p | 0 < p.1}
  equation : ∀ t, 0 < t → ∀ y, t * deriv (fun v => realPart g v y) t =
    (deriv (deriv (realPart g t)) y + y * deriv (realPart g t) y) / 2

private theorem real_analytic {g : ℂ → ℂ} (h : AnalyticAt ℂ g (t:ℂ)) :
    AnalyticAt ℝ (fun x : ℝ => (g x).re) t := by
  have h' : AnalyticAt ℝ g (t:ℂ) := h.restrictScalars
  exact (Complex.reCLM.analyticAt _).comp
    (h'.comp_of_eq (Complex.ofRealCLM.analyticAt t) rfl)

private theorem time_analytic (hf : DifferentiableOn ℂ f domain) (y : ℝ) :
    AnalyticOnNhd ℝ (fun t => realPart f t y) (Ioi 0) := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h : DifferentiableOn ℂ (fun z : ℂ => f (z,y)) U :=
    hf.comp (differentiableOn_id.prodMk (differentiableOn_const (y:ℂ))) (fun _ h => h)
  exact fun t ht => real_analytic (h.analyticOnNhd ho _ ht)

private theorem space_analytic (hf : DifferentiableOn ℂ f domain) (ht : 0 < t) (y : ℝ) :
    AnalyticAt ℝ (realPart f t) y := by
  have h : DifferentiableOn ℂ (fun z : ℂ => f (t,z)) univ :=
    hf.comp ((differentiableOn_const (t:ℂ)).prodMk differentiableOn_id) (fun _ _ => ht)
  exact real_analytic (h.analyticOnNhd isOpen_univ _ (mem_univ _))

private theorem joint_continuity (hF : ∀ n, AnalyticOnNhd ℂ (F n) domain)
    (hv : ∀ vs, TendstoLocallyUniformlyOn (fun n => partials vs (F n))
      (partials vs f) atTop domain) (vs : List (ℂ × ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ => realPart (partials vs f) p.1 p.2) {p | 0 < p.1} := by
  have hA (n : ℕ) : AnalyticOnNhd ℂ (partials vs (F n)) domain := by
    clear hv
    induction vs with
    | nil => exact hF n
    | cons v vs ih => exact partial_analytic ih v
  have hh := (hv vs).continuousOn (Eventually.of_forall
    (fun n => (hA n).differentiableOn.continuousOn)).frequently
  let lift (p : ℝ × ℝ) : ℂ × ℂ := (p.1,p.2)
  have hl : Continuous lift := by unfold lift; fun_prop
  exact Complex.continuous_re.comp_continuousOn (hh.comp hl.continuousOn (fun _ h => h))

/-- `eq:gaussian-transform`. Apply directly to the subsequence and
derivative convergence from `prepare`. No independent convergence
assumption on derivatives of the real restrictions is needed. -/
theorem real_evolution {μs : ℕ → FinitePrior Alt} {a b : ℕ → ℝ}
    (hτ : 0 < τ) (hf : DifferentiableOn ℂ f domain)
    (hv : ∀ vs, TendstoLocallyUniformlyOn
      (fun n => partials vs (transform i (μs n) (a n) τ (b n)))
      (partials vs f) atTop domain) :
    RealEvolution f := by
  let W := fun n => transform i (μs n) (a n) τ (b n)
  have hW (n : ℕ) : AnalyticOnNhd ℂ (W n) domain := transform_analytic i _ _ _ hτ
  let w := fun n (x : (μs n).indices) => derivativeWeight i (a n) (μs n) x /
    mass i (μs n) (a n) τ (b n)
  let u := fun n (x : (μs n).indices) => x.val.b / b n
  have he (n : ℕ) (t : ℝ) (ht : 0 < t) (y : ℝ) :
      W n (t,y) = (gaussianAverage τ (w n) (u n) t y : ℂ) :=
    transform_real i _ _ _ hτ ht y
  refine ⟨?_, time_analytic hf, fun _ ht => space_analytic hf ht,
    joint_continuity hW hv [], ?_, ?_, ?_,
    fun t ht => transfer_pde hτ w u ?_ hf hW hv ht⟩
  · intro t ht y
    have h : Tendsto (fun n => W n (t,y)) atTop (𝓝 (f (t,y))) := (hv []).tendsto_at ht
    have h' := (Complex.continuous_ofReal.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp h)
    refine tendsto_nhds_unique_of_eventuallyEq h' h (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, he n t ht y, Complex.ofReal_re]
  · exact (joint_continuity hW hv [(1,0)]).congr fun p hp =>
      (time_deriv hf hp p.2).deriv
  · exact (joint_continuity hW hv [(0,1)]).congr fun p hp =>
      (space_deriv hf hp p.2).deriv
  · exact (joint_continuity hW hv [(0,1),(0,1)]).congr fun p hp =>
      (second_deriv hf hW hv hp p.2).deriv
  · intro n t ht y
    simp only [realPart, he n t ht y, Complex.ofReal_re]

variable {μs : ℕ → FinitePrior Alt} {a : ℕ → ℝ} {C M : ℝ}

/-- `eq:scale-growth` through `eq:gaussian-transform`. The same
subsequence gives the complex limit, its real evolution equation,
and the bound used for the spectral projection argument. -/
theorem prepare_pde (hτ : 0 < τ) (hM : 3 < M)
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
        RealEvolution f ∧
        ∃ K' : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖f (t, y)‖ ≤ K' * t ^ (-(M/2)) := by
  obtain ⟨m,hm,hg,hr,hi,p,h,hp',hd,h1,he,hv,hb⟩ :=
    prepare i hτ hM ha hp hN hl hC hz
  exact ⟨m,hm,hg,hr,hi,p,h,hp',hd,h1,he,hv,
    real_evolution i (μs := μs ∘ p) (a := a ∘ p) (b := fun n => 2^m (p n)) hτ hd hv,hb⟩

end CLRT.Nuisance
