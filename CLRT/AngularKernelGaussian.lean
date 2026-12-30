module

public import CLRT.AngularKernelIdentity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale

variable {k : ℕ} {ι : Type*} {l : Filter ι}

private theorem ratio_zero_of_neg (i : Fin k) {T U : ι → ℝ} (hT : Tendsto T l atTop)
    (hU : Tendsto U l atTop) (hb : ∀ᶠ n in l, 2*U n ≤ T n) :
    Tendsto (fun n => ratio k (T n) (-↑(U n))) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε)).exists
  have hl := ratio_limit i hT (tendsto_const_nhds (x := -(M:ℂ)))
  have he : ‖Complex.exp (-(M:ℂ))‖ < ε := by simpa [Complex.norm_exp] using hM
  filter_upwards [hl.norm.eventually (gt_mem_nhds he), hU.eventually (eventually_ge_atTop M),
    hT.eventually (eventually_gt_atTop 0), hb] with n hn hm ht hh
  suffices ‖ratio k (T n) (-↑(U n))‖ ≤ ‖ratio k (T n) (-↑M)‖ from this.trans_lt hn
  have hy : 0 ≤ (T n)^2 + 2*T n*(-U n) := by nlinarith
  have hy' : (T n)^2 + 2*T n*(-U n) ≤ (T n)^2 + 2*T n*(-M) := by nlinarith
  simp only [ratio, norm_div, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, ← Complex.ofReal_add,
    sphereEntire_real i hy, sphereEntire_real i (hy.trans hy'), Complex.norm_real,
    Real.norm_of_nonneg (sphereF_pos i hy).le, Real.norm_of_nonneg (sphereF_pos i (hy.trans hy')).le]
  exact div_le_div_of_nonneg_right (sphereF_monotone i hy') (norm_nonneg _)

private def base (A B t c : ℝ) (x : Alt) :=
  (t*(A/B)^2 + c*(x.b/radius x)^2) * (radius x/A) / 2

private def perturb (A B t c : ℝ) (x : Alt) :=
  -(t*(x.b/B)^2 / (radius x/A) + c*(x.b/radius x)^2 * (radius x/A)) / 2

private def phase (B h : ℝ) (x : Alt) := h * (x.b/B) * (x.a/radius x)

private theorem base_limit {A B c : ι → ℝ} {x : ι → Alt} {ρ t c₀ : ℝ}
    (hρ : 0 < ρ) (ht : 0 < t) (hB : Tendsto (fun n => A n/B n) l atTop)
    (hR : Tendsto (fun n => radius (x n)/A n) l (𝓝 ρ))
    (hy : Tendsto (fun n => (x n).b/radius (x n)) l (𝓝 0))
    (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => base (A n) (B n) t (c n) (x n)) l atTop := by
  have h₀ := hc.mul (hy.pow 2)
  have h₁ := (hB.atTop_mul_atTop₀ hB).const_mul_atTop ht
  have h₂ := (h₁.atTop_add h₀).atTop_mul_pos hρ hR
  simpa only [base, sq] using h₂.atTop_div_const (by norm_num : (0:ℝ) < 2)

private theorem base_bound {A B t c : ℝ} (x : Alt) (hA : 0 < A) (hB : 1 ≤ B)
    (ht : t ≤ 1/2) (hc : c ≤ A^2/2) :
    2 * base A B t c x ≤ A*radius x := by
  have hr := radius_pos x
  have hy : (x.b/radius x)^2 ≤ 1 := by
    rw [← complement_sqrt, Real.sq_sqrt (sub_nonneg.mpr (angle_mem _).2)]
    exact sub_le_self _ (angle_mem _).1.le
  have h₁ : t*(A/B)^2 ≤ A^2 / 2 := by
    have hu := pow_le_pow_left₀ (div_nonneg hA.le (zero_le_one.trans hB))
      (div_le_self hA.le hB) 2
    nlinarith [sq_nonneg (A/B)]
  have h₂ : c*(x.b/radius x)^2 ≤ A^2 / 2 :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (mul_le_of_le_one_right (by positivity) hy)
  rw [base, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine le_trans (mul_le_mul_of_nonneg_right (show t*(A/B)^2 + c*(x.b/radius x)^2 ≤ A^2 by
    linarith) (div_pos hr hA).le) ?_
  exact le_of_eq (by field_simp)

private theorem simplify_phase {A B t c h : ℝ} (x : Alt) (hA : 0 < A) (hB : 0 < B) :
    let u := radius x / A
    let y := x.b / radius x
    let z := x.a / radius x;
    -(t*(A/B)^2 + c*y^2)*u/2 + t*(A/B)^2*u/2*z^2 = perturb A B t c x ∧
      h*(A/B)*y*u*z = phase B h x := by
  dsimp only [perturb, phase]
  have hr := radius_pos x
  have hs : radius x ^ 2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
  constructor
  · field_simp
    rw [hs]
    ring
  · field_simp

private def gPair (k : ℕ) (T e f : ℝ) :=
  (ratio k T (e + f*Complex.I) + ratio k T (e - f*Complex.I)) / 2

private theorem simplify_pair {A B t c h : ℝ} (x : Alt) (hA : 0 < A) (hB : 0 < B) :
    let u : ℂ := ↑(radius x / A)
    let y : ℂ := ↑(x.b / radius x)
    let z : ℂ := ↑(x.a / radius x)
    let d : ℂ := ↑(t*(A/B)^2)
    let g : ℂ := ↑(h*(A/B))
    evenPair (ratio k (A*radius x)) (-(d+c*y^2)*u/2) (d*u/2) (g*y*u) z =
      gPair k (A*radius x) (perturb A B t c x) (phase B h x) := by
  dsimp only [evenPair, gPair]
  obtain ⟨h₁,h₂⟩ := simplify_phase (t := t) (c := c) (h := h) x hA hB
  rw [← h₁, ← h₂]
  push_cast
  rfl

private theorem J_gaussian {A B t c h : ℝ} (i : Fin k) (x : Alt) (hA : 0 < A) (hB : 0 < B) :
    let T := A * radius x
    J i A ↑(t/B^2) c ↑(h/B) x =
      (((2/(radius x/A)) / (deriv (sphereF i) (T^2) * (2*T) / sphereF i (T^2)) : ℝ) : ℂ) *
      ((gPair k T (perturb A B t c x) (phase B h x) - ratio k T (-↑(base A B t c x))) /
        (↑(x.a / radius x):ℂ)^2) := by
  dsimp only
  have h₁ : ↑(t/B^2) = ↑(t*(A/B)^2)/(A:ℂ)^2 := by push_cast; field_simp
  have h₂ : ↑(h/B) = ↑(h*(A/B))/(A:ℂ) := by push_cast; field_simp
  rw [h₁, h₂, J_angular i hA]
  rw [simplify_pair x hA hB]
  unfold base
  push_cast
  simp only [neg_mul, neg_div]

private theorem gaussian_pair_limit (i : Fin k) {T e f : ι → ℝ} {e₀ f₀ : ℝ}
    (hT : Tendsto T l atTop) (he : Tendsto e l (𝓝 e₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun n => gPair k (T n) (e n) (f n)) l
      (𝓝 ((Real.exp e₀ * Real.cos f₀ : ℝ):ℂ)) := by
  have hp := ratio_limit i hT (he.ofReal.add (hf.ofReal.mul_const Complex.I))
  have hm := ratio_limit i hT (he.ofReal.sub (hf.ofReal.mul_const Complex.I))
  have hu := (hp.add hm).div_const 2
  rw [sub_eq_add_neg, ← neg_mul (f₀:ℂ), Complex.exp_add, Complex.exp_add, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg] at hu
  convert hu using 2
  · rfl
  push_cast
  ring

private theorem small_angle {A B : ι → ℝ} {x : ι → Alt} {ρ u : ℝ}
    (hρ : 0 < ρ) (hA : Tendsto A l atTop)
    (hB : ∀ᶠ n in l, 1 ≤ B n) (hAB : Tendsto (fun n => A n/B n) l atTop)
    (hR : Tendsto (fun n => radius (x n)/A n) l (𝓝 ρ))
    (hu : Tendsto (fun n => (x n).b/B n) l (𝓝 u)) :
    Tendsto (fun n => (x n).b/radius (x n)) l (𝓝 0) ∧
    Tendsto (fun n => (x n).a/radius (x n)) l (𝓝 1) := by
  have hy := (hu.div_atTop hAB).div hR hρ.ne'
  rw [zero_div] at hy
  have he : Tendsto (fun n => (x n).b/radius (x n)) l (𝓝 0) := by
    refine hy.congr' ?_
    filter_upwards [hA.eventually (eventually_gt_atTop 0), hB] with n ha hb
    have hb' := zero_lt_one.trans_le hb
    have hr := radius_pos (x n)
    rw [Pi.div_apply]
    field_simp
  refine ⟨he,?_⟩
  have h := ((he.pow 2).const_sub 1).sqrt
  norm_num at h
  refine h.congr fun n => ?_
  rw [← complement_sqrt, Real.sq_sqrt (sub_nonneg.mpr (angle_mem _).2),
    sub_sub_cancel, angle_sqrt]

/-- Pointwise moving-parameter limit in `eq:gaussian-transform` with u = lim b/B
and t ∈ (0,1/2]. No rate of divergence of A/B is imposed. -/
theorem J_gaussian_limit (i : Fin k) {A B c : ι → ℝ} {x : ι → Alt} {τ t c₀ u : ℝ}
    (hτ : 0 < τ) (ht : t ∈ Ioc (0:ℝ) (1/2)) (hA : Tendsto A l atTop)
    (hB : ∀ᶠ n in l, 1 ≤ B n) (hAB : Tendsto (fun n => A n/B n) l atTop)
    (hR : Tendsto (fun n => radius (x n)/A n) l (𝓝 (1/τ)))
    (hu : Tendsto (fun n => (x n).b/B n) l (𝓝 u))
    (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => J i (A n) ↑(t/(B n)^2) (c n) ↑(Real.sqrt (t*c n)/B n) (x n)) l
      (𝓝 ((2*τ*Real.exp (-τ*t*u^2/2)*Real.cos (Real.sqrt (t*c₀)*u) : ℝ) : ℂ)) := by
  have hρ : 0 < 1/τ := by positivity
  have hT := signal_atTop hρ hA hR
  obtain ⟨hy,hz⟩ := small_angle hρ hA hB hAB hR hu
  have hbase := base_limit hρ ht.1 hAB hR hy hc
  have hb : ∀ᶠ n in l, 2*base (A n) (B n) t (c n) (x n) ≤ A n*radius (x n) := by
    filter_upwards [hA.eventually (eventually_gt_atTop 0), hB,
      hc.eventually (gt_mem_nhds (lt_add_one c₀)),
      ((hA.atTop_mul_atTop₀ hA).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
        (eventually_ge_atTop (c₀+1))] with n ha hbb hcc hsize
    exact base_bound (x n) ha hbb ht.2 ((hcc.le.trans hsize).trans_eq (by rw [sq]))
  have h₀ := ratio_zero_of_neg i hT hbase hb
  have hphase := (((hc.const_mul t).sqrt.mul hu).mul hz)
  rw [mul_one] at hphase
  have he := ((((hu.pow 2).const_mul t).div hR hρ.ne').add
    ((hc.mul (hy.pow 2)).mul hR)).neg.div_const 2
  rw [show -(t*u^2/(1/τ) + c₀*0^2*(1/τ))/2 = -τ*t*u^2/2 by field_simp; ring] at he
  have hp := gaussian_pair_limit i hT he hphase
  have hq := (hp.sub h₀).div (hz.ofReal.pow 2) (by simp)
  have hm := (((tendsto_const_nhds (x := (2:ℝ))).div hR hρ.ne').div
    ((SphereLimit.derivative_limit i).comp hT) one_ne_zero).ofReal
  have hl := hm.mul hq
  rw [div_one, show 2/(1/τ) = 2*τ by field_simp, sub_zero, Complex.ofReal_one, one_pow, div_one,
    ← Complex.ofReal_mul, ← mul_assoc (2*τ)] at hl
  refine hl.congr' ?_
  filter_upwards [hA.eventually (eventually_gt_atTop 0), hB] with n ha hbb
  exact (J_gaussian i (x n) ha (zero_lt_one.trans_le hbb)).symm

/-- Uniform version of `eq:gaussian-transform` on bounded u = b/B.
The tolerance δ is independent of the observation index and of the parameter. -/
theorem J_gaussian_uniform (i : Fin k) {A B c : ℕ → ℝ} {τ t c₀ : ℝ}
    (hτ : 0 < τ) (ht : t ∈ Ioc (0:ℝ) (1/2)) (hA : Tendsto A atTop atTop)
    (hB : ∀ n, 1 ≤ B n) (hAB : Tendsto (fun n => A n/B n) atTop atTop)
    (hc : Tendsto c atTop (𝓝 c₀)) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x : Alt, x.b/B n ≤ U →
      |radius x/A n - 1/τ| < δ →
      ‖J i (A n) ↑(t/(B n)^2) (c n) ↑(Real.sqrt (t*c n)/B n) x -
        ((2*τ*Real.exp (-τ*t*(x.b/B n)^2/2)*Real.cos (Real.sqrt (t*c₀)*(x.b/B n)) : ℝ) : ℂ)‖
        < ε := by
  by_contra! he
  have hh (m : ℕ) : ∃ n ≥ m, ∃ x : Alt, x.b/B n ≤ U ∧
      |radius x / A n - 1/τ| < 1/((m:ℝ)+1) ∧
      ε ≤ ‖J i (A n) ↑(t/(B n)^2) (c n) ↑(Real.sqrt (t*c n)/B n) x -
        ((2*τ*Real.exp (-τ*t*(x.b/B n)^2/2)*Real.cos (Real.sqrt (t*c₀)*(x.b/B n)) : ℝ) : ℂ)‖ := by
    obtain ⟨n,hn,h⟩ := ((he (1/((m:ℝ)+1)) (by positivity)).and_eventually
      (eventually_ge_atTop m)).exists
    exact ⟨n,h,hn⟩
  choose n hn x hx hr hbad using hh
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hR : Tendsto (fun m => radius (x m) / A (n m)) atTop (𝓝 (1/τ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
      (fun m => (Real.dist_eq _ _).trans_le (hr m).le)
  have hh' : ∀ m, (x m).b/B (n m) ∈ Icc (0:ℝ) U :=
    fun m => ⟨div_nonneg (x m).hb (zero_le_one.trans (hB _)), hx m⟩
  obtain ⟨u,_,e,he',hu⟩ := isCompact_Icc.tendsto_subseq hh'
  have hm := hn'.comp he'.tendsto_atTop
  have h₁ := J_gaussian_limit i (x := x ∘ e) (B := B ∘ n ∘ e) hτ ht (hA.comp hm)
    (Eventually.of_forall fun _ => hB _) (hAB.comp hm)
    (hR.comp he'.tendsto_atTop) hu (hc.comp hm)
  have h₂ := (((Real.continuous_exp.tendsto _).comp (((hu.pow 2).const_mul (-τ*t)).div_const 2)).const_mul (2*τ)).mul
    ((Real.continuous_cos.tendsto _).comp (hu.const_mul (Real.sqrt (t*c₀))))
  have h₃ := (h₁.sub h₂.ofReal).norm
  rw [sub_self, norm_zero] at h₃
  obtain ⟨m,hm'⟩ := (h₃.eventually (gt_mem_nhds hε)).exists
  exact (hbad (e m)).not_gt hm'

end CLRT.Scale
