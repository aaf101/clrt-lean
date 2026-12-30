module

public import CLRT.WeightedConcentrationGlobal
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale

variable {k : ℕ} {ι : Type*} {l : Filter ι}

private theorem translate_limit (i : Fin k) {t : ι → ℝ} {z : ι → ℂ} {d : ℂ}
    (ht : Tendsto t l atTop) (hz : Tendsto z l (𝓝 d)) :
    Tendsto (fun n => sphereEntire k (((t n : ℂ)+z n)^2) /
      sphereEntire k ((t n : ℂ)^2)) l (𝓝 (Complex.exp d)) := by
  apply hz.cexp.congr_dist
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le dist_nonneg,
    fun b hb => ?_⟩
  filter_upwards [ht.eventually (tendstoUniformlyOn_iff.mp
    (SphereLimit.displacement i (‖d‖+1)) b hb),
    hz.norm.eventually (gt_mem_nhds (show ‖d‖ < ‖d‖+1 by linarith))] with n h₁ h₂
  exact h₁ _ (by simpa [mem_closedBall] using le_of_lt h₂)

private theorem root_formula (a : ℂ) : Complex.sqrt a ^ 2 = a := by
  rw [Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private theorem displacement_sq (t z : ℂ) (ht : t ≠ 0)
    (h : Complex.sqrt (1+2*z/t)+1 ≠ 0) :
    (t+2*z/(Complex.sqrt (1+2*z/t)+1))^2 = t^2+2*t*z := by
  have he : 2*z/(Complex.sqrt (1+2*z/t)+1) = t * (Complex.sqrt (1+2*z/t)-1) := by
    rw [div_eq_iff h, mul_assoc, mul_comm (_ - 1), ← sq_sub_sq, root_formula]
    field_simp
    ring
  rw [he, show t+t*(Complex.sqrt (1+2*z/t)-1) = t * Complex.sqrt (1+2*z/t) by ring,
    mul_pow, root_formula]
  field_simp

/-- The normalized transform at a linear perturbation of the squared signal in
`eq:angulartransform` and `eq:gaussian-transform`. -/
def ratio (k : ℕ) (t : ℝ) (z : ℂ) :=
  sphereEntire k ((t:ℂ)^2 + 2*t*z) / sphereEntire k ((t:ℂ)^2)

/-- A moving complex perturbation, without a separately assumed square-root expansion. -/
theorem ratio_limit (i : Fin k) {t : ι → ℝ} {z : ι → ℂ} {d : ℂ}
    (ht : Tendsto t l atTop) (hz : Tendsto z l (𝓝 d)) :
    Tendsto (fun n => ratio k (t n) (z n)) l (𝓝 (Complex.exp d)) := by
  have hi := (tendsto_inv_atTop_zero.comp ht).ofReal
  simp only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] at hi
  have hu := ((hz.const_mul 2).mul hi).const_add 1
  simp only [mul_zero, add_zero, ← div_eq_mul_inv] at hu
  have hr := ((Complex.continuousAt_sqrt (z := 1)
      (Or.inl (by simp))).tendsto.comp hu).add_const 1
  simp only [Function.comp_def, Complex.sqrt_one] at hr
  have hs := (hz.const_mul 2).div hr (by norm_num)
  rw [show 2*d/(1+1) = d by ring] at hs
  apply (translate_limit i ht hs).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hr.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)] with n hn h
  rw [Pi.div_apply, ratio, displacement_sq _ _ (by exact_mod_cast (ne_of_gt hn)) h]

private theorem dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ ∈ 𝓝 (0:ℂ))).mpr
    hf.differentiableOn)

private theorem slope_uniform {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n)) (hf : Differentiable ℂ f)
    (hu : TendstoUniformlyOn F f l (closedBall 0 2)) :
    TendstoUniformlyOn (fun n => dslope (F n) 0) (dslope f 0) l (closedBall 0 2) := by
  refine tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [tendstoUniformlyOn_iff.mp hu (ε/2) (by positivity)] with n hn
  intro z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := 2))
    ((dslope_entire hf).sub (dslope_entire (hF n))).diffContOnCl _ (z := z)
  · rwa [closure_ball _ (by norm_num)]
  intro y hy
  rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hy
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  simp only [Pi.sub_apply, dslope_of_ne _ hy', slope_def_field, sub_zero, ← sub_div,
    norm_div, hy]
  rw [sub_sub_sub_comm]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith only [hn y (mem_closedBall_zero_iff.mpr hy.le), hn 0 (mem_closedBall_self (by norm_num))]

/-- Symmetrization in the two roots of wc. We vary the signed amplitude
a/R to handle the removable singularity at v = 0 in `eq:angulartransform`. -/
def evenPair (f : ℂ → ℂ) (U V W z : ℂ) :=
  (f (U + V*z^2 + W*z*Complex.I) + f (U + V*z^2 - W*z*Complex.I))/2

private theorem pair_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (U V W : ℂ) :
    Differentiable ℂ (evenPair f U V W) := by
  unfold evenPair
  fun_prop

private theorem pair_even (f : ℂ → ℂ) (U V W : ℂ) :
    Function.Even (evenPair f U V W) := by
  intro z
  rw [evenPair, evenPair, neg_sq, mul_neg, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add, add_comm (f _)]

private theorem pair_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (U V W : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    dslope (dslope (evenPair f U V W) 0) 0 z = (evenPair f U V W z - f U)/z^2 := by
  let g := evenPair f U V W
  have he : (fun x => g (-x)) = g := funext (pair_even f U V W)
  have hd := ((pair_entire hf U V W) (-0)).hasDerivAt.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
  change HasDerivAt (fun x => g (-x)) (deriv g (-0) * -1) 0 at hd
  rw [he, neg_zero] at hd
  have hs : deriv g 0 = 0 := by linear_combination hd.deriv / 2
  change deriv (evenPair f U V W) 0 = 0 at hs
  rw [dslope_of_ne _ hz, slope_def_field, dslope_of_ne _ hz, dslope_same, hs, slope_def_field]
  simp [evenPair, div_div, sq]

private theorem ratio_entire (i : Fin k) (t : ℝ) : Differentiable ℂ (ratio k t) := by
  have h : Differentiable ℂ (sphereEntire k) := fun z => (sphereEntire_hasDerivAt i z).differentiableAt
  unfold ratio
  fun_prop

private theorem pair_uniform (i : Fin k) {t : ι → ℝ} {U V W : ι → ℂ} {a b c : ℂ}
    (ht : Tendsto t l atTop) (hU : Tendsto U l (𝓝 a)) (hV : Tendsto V l (𝓝 b))
    (hW : Tendsto W l (𝓝 c)) :
    TendstoLocallyUniformly (fun n => evenPair (ratio k (t n)) (U n) (V n) (W n))
      (evenPair Complex.exp a b c) l := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
  have h₁ : Tendsto (@Prod.fst ι ℂ) (l ×ˢ 𝓝 z) l := tendsto_fst
  have h₂ : Tendsto (@Prod.snd ι ℂ) (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have h₀ := ((pair_entire Complex.differentiable_exp a b c).continuous.tendsto z).comp h₂
  have hx := (hU.comp h₁).add ((hV.comp h₁).mul (h₂.pow 2))
  have hy := ((hW.comp h₁).mul h₂).mul_const Complex.I
  refine (h₀.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  exact ((ratio_limit i (ht.comp h₁) (hx.add hy)).add
    (ratio_limit i (ht.comp h₁) (hx.sub hy))).div_const 2

/-- Continuous extension of the quotient in `eq:angulartransform` after
multiplication by the common factor exp(U). -/
def angular (U V W : ℂ) := dslope (dslope (evenPair Complex.exp U V W) 0) 0

/-- The uniform removal of the apparent singularity at v = 0 in
`eq:angulartransform`. The argument uses the maximum modulus principle
twice, so no lower bound on the rate at which a/R may vanish is needed. -/
theorem angular_limit (i : Fin k) {t : ι → ℝ} {U V W z : ι → ℂ} {a b c d : ℂ}
    (ht : Tendsto t l atTop) (hU : Tendsto U l (𝓝 a)) (hV : Tendsto V l (𝓝 b))
    (hW : Tendsto W l (𝓝 c)) (hz : Tendsto z l (𝓝 d))
    (hzn : ∀ᶠ n in l, z n ≠ 0 ∧ ‖z n‖ ≤ 2) :
    Tendsto (fun n => (evenPair (ratio k (t n)) (U n) (V n) (W n) (z n) -
      ratio k (t n) (U n))/(z n)^2) l (𝓝 (angular a b c d)) := by
  have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (pair_uniform i ht hU hV hW) _ (isCompact_closedBall 0 2)
  have hF := fun n => pair_entire (ratio_entire i (t n)) (U n) (V n) (W n)
  have hf := pair_entire Complex.differentiable_exp a b c
  have hu := slope_uniform (fun n => dslope_entire (hF n)) (dslope_entire hf)
    (slope_uniform hF hf h₁)
  apply (((dslope_entire (dslope_entire hf)).continuous.tendsto d).comp hz).congr_dist
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le dist_nonneg,
    fun b hb => ?_⟩
  filter_upwards [tendstoUniformlyOn_iff.mp hu b hb, hzn] with n hn h
  simpa only [Function.comp_apply, pair_slope (ratio_entire i (t n)) _ _ _ h.1]
    using hn _ (mem_closedBall_zero_iff.mpr h.2)

private theorem pair_exp (U V W : ℂ) :
    evenPair Complex.exp U V W =
      fun z => Complex.exp (U + V*z^2) * Complex.cos (W*z) := by
  funext z
  rw [evenPair, sub_eq_add_neg, ← neg_mul (W*z), Complex.exp_add (_ + _),
    Complex.exp_add (_ + _), Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Explicit form of the quotient away from v = 0 in `eq:angulartransform`. -/
theorem angular_nonzero (U V W : ℂ) {z : ℂ} (hz : z ≠ 0) :
    angular U V W z =
      Complex.exp U * ((Complex.exp (V*z^2) * Complex.cos (W*z) - 1)/z^2) := by
  rw [angular, pair_slope Complex.differentiable_exp _ _ _ hz, pair_exp]
  simp only [Complex.exp_add]
  ring

private theorem second_slope {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    dslope (dslope f 0) 0 0 = deriv (deriv f) 0 / 2 := by
  let g := dslope f 0
  have hg := dslope_entire hf
  have he : (fun z => z * g z + f 0) = f := by
    funext z
    simpa [smul_eq_mul, sub_eq_iff_eq_add, g] using
      (eq_sub_iff_add_eq.mp (sub_smul_dslope f 0 z))
  have h₁ : deriv f = fun z => g z + z * deriv g z := by
    funext z
    have h := ((hasDerivAt_id' z).mul (hg z).hasDerivAt).add_const (f 0)
    change HasDerivAt (fun z => z * g z + f 0) _ z at h
    rw [he] at h
    simpa [g] using h.deriv
  have h₂ := (hg 0).hasDerivAt.add ((hasDerivAt_id' (0:ℂ)).mul (hg.deriv 0).hasDerivAt)
  rw [dslope_same, h₁]
  change deriv g 0 = deriv (fun z => g z + z * deriv g z) 0 / 2
  change HasDerivAt (fun z => g z + z * deriv g z) (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 at h₂
  rw [h₂.deriv]
  ring

/-- Removable value at the endpoint v = 0 of `eq:angulartransform`. -/
theorem angular_zero (U V W : ℂ) :
    angular U V W 0 = Complex.exp U * (V - W^2/2) := by
  rw [angular, second_slope (pair_entire Complex.differentiable_exp _ _ _), pair_exp]
  have h₁ := fun z : ℂ =>
    ((((hasDerivAt_id' z).fun_pow 2).const_mul V).const_add U).cexp
  have h₂ := fun z : ℂ => ((hasDerivAt_id' z).const_mul W).ccos
  have he : deriv (fun z : ℂ => Complex.exp (U+V*z^2) * Complex.cos (W*z)) =
      fun z => Complex.exp (U+V*z^2) * (V*(2*z)) * Complex.cos (W*z) +
        Complex.exp (U+V*z^2) * (-Complex.sin (W*z)*W) := by
    funext z
    refine ((h₁ z).mul (h₂ z)).deriv.trans ?_
    simp
  rw [he]
  have h₃ := (((h₁ 0).mul (((hasDerivAt_id' (0:ℂ)).const_mul 2).const_mul V)).mul
      (h₂ 0)).add ((h₁ 0).mul ((((hasDerivAt_id' (0:ℂ)).const_mul W).csin.neg).mul_const W))
  refine (congrArg (fun x : ℂ => x/2) h₃.deriv).trans ?_
  simp
  ring

/-- `eq:J` in the coordinates of the angular argument. Here w = d/A²
and the chosen square root of wc is g/A. -/
theorem J_angular (i : Fin k) {A : ℝ} (hA : 0 < A) (c d g : ℂ) (x : Alt) :
    let T := A * radius x
    let u : ℂ := ↑(radius x / A)
    let y : ℂ := ↑(x.b / radius x)
    let z : ℂ := ↑(x.a / radius x)
    let U := -(d+c*y^2)*u/2
    let V := d*u/2
    let W := g*y*u
    J i A (d/(A:ℂ)^2) c (g/A) x =
      (((2/(radius x/A)) / (deriv (sphereF i) (T^2) * (2*T) / sphereF i (T^2)) : ℝ) : ℂ) *
      ((evenPair (ratio k T) U V W z - ratio k T U) / z^2) := by
  dsimp only
  have hR := radius_pos x
  have ht := mul_pos hA hR
  have hf := sphereF_pos i (sq_nonneg (A*radius x))
  have hp := sphereF_deriv_pos i (sq_pos_of_pos ht)
  have ha := x.ha
  have hy : Yzero A (d/(A:ℂ)^2) c x = ((↑(A*radius x) : ℂ)^2 +
      2*↑(A*radius x) * (-(d+c*(↑(x.b / radius x):ℂ)^2)*↑(radius x / A)/2)) := by
    rw [Yzero]
    push_cast
    field_simp
    ring
  have he : ∀ r : ℂ, x.a * step A (d/(A:ℂ)^2) (r/A) x =
      2*↑(A*radius x) * (d*↑(radius x / A)/2*(↑(x.a / radius x):ℂ)^2 +
        r*↑(x.b / radius x)*↑(radius x / A)*↑(x.a / radius x)*Complex.I) := by
    intro r
    rw [step]
    push_cast
    field_simp
  rw [J, comparison, evenPair]
  simp only [ratio, hy, ← neg_div, he, neg_mul, ← sub_eq_add_neg, mul_add, mul_sub]
  simp only [← Complex.ofReal_pow (A*radius x), sphereEntire_real i (sq_nonneg (A*radius x))]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_pow] at hf hp
  field_simp
  ring_nf

/-- Angular coordinate v of `eq:J`. -/
def angle (x : Alt) := (x.a / radius x)^2

theorem angle_mem (x : Alt) : angle x ∈ Ioc (0:ℝ) 1 := by
  have hr := radius_pos x
  refine ⟨sq_pos_of_pos (div_pos x.ha hr), ?_⟩
  have hs : radius x ^ 2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
  rw [angle, div_pow, div_le_one (by positivity), hs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem angle_sqrt (x : Alt) : Real.sqrt (angle x) = x.a / radius x :=
  Real.sqrt_sq (div_nonneg x.ha.le (radius_pos x).le)

theorem complement_sqrt (x : Alt) : Real.sqrt (1-angle x) = x.b / radius x := by
  have hr := radius_pos x
  have hs : radius x ^ 2 = x.a^2+x.b^2 := Real.sq_sqrt (by positivity)
  have he : 1-angle x = (x.b / radius x)^2 := by
    rw [angle, div_pow, div_pow, ← sub_eq_zero, sub_sub, ← add_div, ← hs, div_self (by positivity),
      sub_self]
  rw [he, Real.sqrt_sq (div_nonneg x.hb hr.le)]

theorem signal_atTop {A : ι → ℝ} {x : ι → Alt} {ρ : ℝ} (hρ : 0 < ρ)
    (hA : Tendsto A l atTop) (hR : Tendsto (fun n => radius (x n)/A n) l (𝓝 ρ)) :
    Tendsto (fun n => A n * radius (x n)) l atTop := by
  refine hA.atTop_mul_atTop₀ ((hA.atTop_mul_pos hρ hR).congr' ?_)
  filter_upwards [hA.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel₀ _ hn.ne'

/-- The limiting integrand in `eq:angulartransform`, with ρ = lim R/A.
For the angular identity d = τs², g = s√(τc), and ρ = 1/τ. -/
def angularKernel (ρ : ℝ) (c d g : ℂ) (v : ℝ) :=
  ((2/ρ : ℝ) : ℂ) * angular (-(d+c*(↑(Real.sqrt (1-v)):ℂ)^2)*ρ/2)
    (d*ρ/2) (g*↑(Real.sqrt (1-v))*ρ) (Real.sqrt v)

/-- Within-band convergence of the actual normalized kernel in `eq:J`
to the angular integrand in `eq:angulartransform`, including both endpoints. -/
theorem J_angular_limit (i : Fin k) {A : ι → ℝ} {x : ι → Alt} {ρ v : ℝ}
    {c d g : ι → ℂ} {c₀ d₀ g₀ : ℂ} (hρ : 0 < ρ)
    (hA : Tendsto A l atTop) (hR : Tendsto (fun n => radius (x n)/A n) l (𝓝 ρ))
    (hv : Tendsto (fun n => angle (x n)) l (𝓝 v))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun n => J i (A n) (d n/(A n:ℂ)^2) (c n) (g n/A n) (x n))
      l (𝓝 (angularKernel ρ c₀ d₀ g₀ v)) := by
  have ht := signal_atTop hρ hA hR
  have hy := (hv.const_sub 1).sqrt.ofReal
  have hz := hv.sqrt.ofReal
  simp only [angle_sqrt, complement_sqrt] at hy hz
  have hzn : ∀ᶠ n in l, ((x n).a / radius (x n) : ℝ) ≠ 0 ∧
      ‖(((x n).a / radius (x n) : ℝ) : ℂ)‖ ≤ 2 := by
    refine Eventually.of_forall fun n => ?_
    have hp := div_pos (x n).ha (radius_pos (x n))
    refine ⟨hp.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
    have he := (angle_mem (x n)).2
    unfold angle at he
    nlinarith
  have h₂ := angular_limit i ht (((hd.add (hc.mul (hy.pow 2))).neg.mul
    hR.ofReal).div_const 2) ((hd.mul hR.ofReal).div_const 2)
    ((hg.mul hy).mul hR.ofReal) hz (by simpa only [ne_eq, Complex.ofReal_eq_zero] using hzn)
  have h₁ := (((tendsto_const_nhds (x := (2:ℝ))).div hR hρ.ne').div
    ((SphereLimit.derivative_limit i).comp ht) one_ne_zero).ofReal
  rw [div_one] at h₁
  apply (h₁.mul h₂).congr'
  filter_upwards [hA.eventually (eventually_gt_atTop 0)] with n hn
  exact (J_angular i hn (c n) (d n) (g n) (x n)).symm

private theorem angular_cont {U V W z : ι → ℂ} {a b c d : ℂ}
    (hU : Tendsto U l (𝓝 a)) (hV : Tendsto V l (𝓝 b))
    (hW : Tendsto W l (𝓝 c)) (hz : Tendsto z l (𝓝 d)) (hd : ‖d‖ < 2) :
    Tendsto (fun n => angular (U n) (V n) (W n) (z n)) l (𝓝 (angular a b c d)) := by
  have he : TendstoLocallyUniformly (fun n => evenPair Complex.exp (U n) (V n) (W n))
      (evenPair Complex.exp a b c) l := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun y => ?_
    have h₁ : Tendsto (@Prod.fst ι ℂ) (l ×ˢ 𝓝 y) l := tendsto_fst
    have h₂ : Tendsto (@Prod.snd ι ℂ) (l ×ˢ 𝓝 y) (𝓝 y) := tendsto_snd
    have h₀ := ((pair_entire Complex.differentiable_exp a b c).continuous.tendsto y).comp h₂
    have hx := (hU.comp h₁).add ((hV.comp h₁).mul (h₂.pow 2))
    have hy := ((hW.comp h₁).mul h₂).mul_const Complex.I
    refine (h₀.prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
    exact ((hx.add hy).cexp.add (hx.sub hy).cexp).div_const 2
  have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp he _ (isCompact_closedBall 0 2)
  have hF := fun n => pair_entire Complex.differentiable_exp (U n) (V n) (W n)
  have hf := pair_entire Complex.differentiable_exp a b c
  have hu := slope_uniform (fun n => dslope_entire (hF n)) (dslope_entire hf)
    (slope_uniform hF hf h₁)
  exact hu.tendsto_comp (dslope_entire (dslope_entire hf)).continuous.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hz, (hz.norm.eventually (gt_mem_nhds hd)).mono fun _ h =>
      mem_closedBall_zero_iff.mpr h.le⟩)

/-- The limit kernel is continuous across the entire angular interval in
`eq:angulartransform`, in particular at v = 0. -/
theorem angular_continuous (ρ : ℝ) (c d g : ℂ) :
    ContinuousOn (angularKernel ρ c d g) (Icc (0:ℝ) 1) := by
  intro v hv
  have h : Tendsto id (𝓝[Icc (0:ℝ) 1] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hy := (h.const_sub 1).sqrt.ofReal
  refine (angular_cont (((hy.pow 2).const_mul c |>.const_add d).neg.mul_const (ρ:ℂ) |>.div_const 2)
    tendsto_const_nhds ((hy.const_mul g).mul_const (ρ:ℂ)) h.sqrt.ofReal ?_).const_mul _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hl := Real.sqrt_le_sqrt hv.2
  rw [Real.sqrt_one] at hl
  linarith

/-- Maximum-modulus estimate on the symmetrized kernel after division by
the squared amplitude, used in the real column of `eq:kernel-bounds`. -/
theorem pair_bound (i : Fin k) {T r C : ℝ} {U V W z : ℂ} (hr : 1/2 ≤ r)
    (hz : z ≠ 0) (hz' : ‖z‖ ≤ r)
    (hb : ∀ w : ℂ, ‖w‖ ≤ r → ‖ratio k T (U+V*w^2+W*w*Complex.I)‖ ≤ C) :
    ‖(evenPair (ratio k T) U V W z - ratio k T U) / z^2‖ ≤ 8*C := by
  have h₀ : ‖ratio k T U‖ ≤ C := by simpa using hb 0 (by rw [norm_zero]; linarith)
  have hc := (norm_nonneg _).trans h₀
  have hrp : 0 < r := by linarith
  rw [← pair_slope (ratio_entire i T) _ _ _ hz]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := r))
    (dslope_entire (dslope_entire (pair_entire (ratio_entire i T) U V W))).diffContOnCl ?_
    (by rw [closure_ball _ hrp.ne']; exact mem_closedBall_zero_iff.mpr hz')
  intro y hy
  rw [frontier_ball _ hrp.ne', mem_sphere_zero_iff_norm] at hy
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne hrp.ne')
  have hm := hb (-y) (by rw [norm_neg, hy])
  rw [neg_sq, mul_neg, neg_mul, ← sub_eq_add_neg] at hm
  have he : ‖evenPair (ratio k T) U V W y‖ ≤ C := by
    rw [evenPair, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le _ _).trans ((add_le_add (hb _ hy.le) hm).trans_eq (by ring))
  rw [pair_slope (ratio_entire i T) _ _ _ hy', norm_div, norm_pow, hy, div_le_iff₀ (by positivity)]
  exact (norm_sub_le _ _).trans ((add_le_add he h₀).trans (by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ r^2 by nlinarith) hc]))

end CLRT.Scale
