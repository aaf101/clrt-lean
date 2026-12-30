module

public import CLRT.AngularKernelGaussian

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale

variable {k : ℕ}

private theorem entire_real_bound (i : Fin k) (z : ℂ) :
    ‖sphereEntire k z‖ ≤ sphereF i ‖z‖ := by
  have hp (n : ℕ) : 0 ≤ sphereCoeff k n := by
    unfold sphereCoeff rising
    positivity
  have he : HasSum (fun n : ℕ => ‖(sphereCoeff k n : ℂ) * z^n‖) (sphereF i ‖z‖) := by
    simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hp _)]
    exact sphereF_hasSum i (norm_nonneg z)
  exact (norm_tsum_le_tsum_norm he.summable).trans_eq he.tsum_eq

private theorem sphere_ratio_decay (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ T/2 →
      sphereF i ((T-D)^2) / sphereF i (T^2) ≤ Real.exp (-D/2) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((SphereLimit.derivative_limit i).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  let f := fun t : ℝ => Real.log (sphereF i (t^2)) - t/2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (deriv (sphereF i) (t^2)*(2*t)/sphereF i (t^2) - 1/2) t := by
    have h := (sphereF_hasDerivAt i 0 (sq_pos_of_pos ht)).differentiableAt.hasDerivAt
    have hp : HasDerivAt (sphereF i ∘ fun x : ℝ => x^2) (deriv (sphereF i) (t^2)*(2*t)) t := by
      have h₁ := (hasDerivAt_id' t).fun_pow 2
      simp at h₁
      exact HasDerivAt.comp t h h₁
    exact ((hp.log
      (sphereF_pos i (sq_nonneg t)).ne').sub ((hasDerivAt_id' t).div_const 2))
  filter_upwards [eventually_ge_atTop (2*L), eventually_gt_atTop (0:ℝ)] with T h ht
  intro D hD hD'
  have hf : DifferentiableOn ℝ f (Icc (T-D) T) := fun t hh =>
    (hd t (by linarith [hh.1])).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (T-D) T) hf.continuousOn
    (hf.mono interior_subset) (by
      intro t hh
      have hl := (interior_subset hh).1
      rw [(hd t (by linarith)).deriv]
      exact sub_nonneg.mpr (hL t (by linarith)).le)
  have he := hm (left_mem_Icc.mpr (sub_le_self _ hD)) (right_mem_Icc.mpr (sub_le_self _ hD))
    (sub_le_self _ hD)
  unfold f at he
  rw [← Real.log_le_iff_le_exp (div_pos (sphereF_pos i (sq_nonneg _)) (sphereF_pos i (sq_nonneg _))),
    Real.log_div (sphereF_pos i (sq_nonneg _)).ne' (sphereF_pos i (sq_nonneg _)).ne']
  linarith

/-- The tilted-sphere bound used in `eq:kernel-bounds`. It follows directly
from the limiting logarithmic derivative, with no polynomial loss. -/
theorem ratio_decay (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ (z : ℂ) (D : ℝ), 0 ≤ D → D ≤ T/2 →
      ‖(T:ℂ)^2 + 2*T*z‖ ≤ (T-D)^2 → ‖ratio k T z‖ ≤ Real.exp (-D/2) := by
  filter_upwards [sphere_ratio_decay i] with T h
  intro z D hd hd' hz
  rw [ratio, norm_div, ← Complex.ofReal_pow T, sphereEntire_real i (sq_nonneg _),
    Complex.norm_real, Real.norm_of_nonneg (sphereF_pos i (sq_nonneg _)).le]
  refine le_trans ?_ (h D hd hd')
  apply div_le_div_of_nonneg_right _ (sphereF_pos i (sq_nonneg _)).le
  exact (entire_real_bound i _).trans (sphereF_monotone i (by rwa [Complex.ofReal_pow]))

private theorem tube_bound {T a b h r D : ℝ} (hT : 0 < T) (ha : 0 ≤ T-2*a)
    (hb : 0 ≤ b) (hr : r ≤ 1) (hh : b*r^2 + |h| + D ≤ a) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖(T:ℂ)^2 + 2*T*(-(a:ℂ)+b*w^2+h*w*Complex.I)‖ ≤ (T-D)^2 := by
  have he : (T:ℂ)^2 + 2*T*(-(a:ℂ)+b*w^2+h*w*Complex.I) =
      ↑(T*(T-2*a)) + (↑(2*T):ℂ)*(b*w^2+h*w*Complex.I) := by push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hT.le ha), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2*T)]
  have h₁ : ‖(b:ℂ)*w^2+h*w*Complex.I‖ ≤ b*r^2 + |h| := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, norm_pow,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hb)
      (mul_le_of_le_one_right (abs_nonneg _) (hw.trans hr))
  nlinarith [mul_le_mul_of_nonneg_left (show ‖(b:ℂ)*w^2+h*w*Complex.I‖ ≤ a-D by linarith) hT.le,
    sq_nonneg D]

private theorem absorb_cross {c d y g : ℝ} (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg : g^2 = d*c) (hu : 64*c ≤ d*y^2) : |g*y| ≤ d*y^2/8 := by
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ d*y^2 by positivity)
  have he : |g*y|^2 ≤ (d*y^2/8)^2 := by
    rw [sq_abs, mul_pow g, hg]
    linarith only [hh]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp he

private theorem pair_decay (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ (ρ c d g y z : ℝ), 0 < ρ → 0 ≤ c → 0 ≤ d →
    g^2 = d*c → z ≠ 0 → y^2+z^2 = 1 → (d+c*y^2)*ρ ≤ T → 64*c ≤ d*y^2 →
    ‖(evenPair (ratio k T) (-(↑d+↑c*(y:ℂ)^2)*↑ρ/2) (↑d*↑ρ/2)
      (↑g*↑y*↑ρ) (z:ℂ) - ratio k T (-(↑d+↑c*(y:ℂ)^2)*↑ρ/2)) / (z:ℂ)^2‖ ≤
      8*Real.exp (-(d*y^2*ρ/8)/2) := by
  filter_upwards [ratio_decay i, eventually_gt_atTop (0:ℝ)] with T he hT
  intro ρ c d g y z hρ hc hd hg hz hy hb hu
  let r := max |z| (1/2)
  have hr : 1/2 ≤ r := le_max_right _ _
  have hr' : r ≤ 1 := max_le (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg y])) (by norm_num)
  have hs : r^2 ≤ 1-y^2/2 := by
    unfold r
    rcases le_total |z| (1/2) with h|h
    · rw [max_eq_right h]; nlinarith [sq_nonneg z]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg y]
  refine pair_bound i (z := (z:ℂ)) hr (by exact_mod_cast hz) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_max_left _ _) ?_
  intro w hw
  have hD : d*y^2*ρ/8 ≤ T/2 := by
    nlinarith [mul_nonneg (mul_nonneg hc (sq_nonneg y)) hρ.le,
      mul_le_mul_of_nonneg_left (show y^2 ≤ 1 by nlinarith [sq_nonneg z]) (mul_nonneg hd hρ.le)]
  apply he _ _ (by positivity) hD
  have he' := tube_bound (a := (d+c*y^2)*ρ/2) (b := d*ρ/2) (h := g*y*ρ) (D := d*y^2*ρ/8)
    hT (by linarith) (by positivity) hr' (by
      rw [abs_mul,abs_of_pos hρ]
      nlinarith only [mul_le_mul_of_nonneg_left (absorb_cross hc hd hg hu) hρ.le,
        mul_le_mul_of_nonneg_left hs (mul_nonneg hd hρ.le),
        mul_nonneg (mul_nonneg hc (sq_nonneg y)) hρ.le]) hw
  push_cast at he'
  simpa only [neg_mul, neg_div] using he'

private theorem J_reduced (i : Fin k) :
    ∀ᶠ T : ℝ in atTop, ∀ (A c d g : ℝ) (x : Alt), 0 < A → T = A*radius x → 0 ≤ c →
      0 ≤ d → g^2 = d*c → d+c ≤ A^2 → 64*c ≤ d*(x.b/radius x)^2 →
      ‖J i A (↑d/(A:ℂ)^2) c (↑g/A) x‖ ≤
        32 / (radius x/A) * Real.exp (-(d*(x.b/radius x)^2*(radius x/A)/8)/2) := by
  filter_upwards [pair_decay i, (SphereLimit.derivative_limit i).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with T he hp
  intro A c d g x hA ht hc hd hg hb hu
  subst T
  have hr := radius_pos x
  have hρ := div_pos hr hA
  have hs : (x.b/radius x)^2 + (x.a/radius x)^2 = 1 := by
    rw [← complement_sqrt, Real.sq_sqrt (sub_nonneg.mpr (angle_mem _).2), ← angle, sub_add_cancel]
  have hz := (div_pos x.ha hr).ne'
  have hh := he _ _ _ _ _ _ hρ hc hd hg hz hs (by
    refine le_trans (mul_le_mul_of_nonneg_right (show d+c*(x.b/radius x)^2 ≤ A^2 by
      nlinarith [mul_nonneg hc (sq_nonneg (x.a/radius x))]) hρ.le) (le_of_eq (by field_simp))) hu
  let q := deriv (sphereF i) ((A*radius x)^2) * (2*(A*radius x)) / sphereF i ((A*radius x)^2)
  change 1/2 < q at hp
  have hq : 0 < q := by linarith
  have hk : (2/(radius x/A))/q ≤ 4/(radius x/A) := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).mpr (by linarith)) hρ.le
  rw [J_angular i hA]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ 2 / (radius x/A) / q by positivity)]
  exact (mul_le_mul hk hh (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Real-column version of `eq:kernel-bounds` for the tail in
`eq:gaussian-transform`. A moving disk in a/R handles both angular
regimes together and gives Gaussian decay even when a/R is tiny. -/
theorem J_gaussian_tail (i : Fin k) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ A : ℝ in atTop, ∀ (B t c : ℝ) (x : Alt), 1 ≤ B → t ∈ Ioc (0:ℝ) (1/2) →
      0 ≤ c → c ≤ A^2/2 → radius x/A ∈ Icc (1/(2*τ)) (2/τ) →
      64*c*(2/τ)^2 ≤ t*(x.b/B)^2 →
      ‖J i A ↑(t/B^2) c ↑(Real.sqrt (t*c)/B) x‖ ≤
        64*τ * Real.exp (-τ*t*(x.b/B)^2/32) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (J_reduced i)
  have ht : Tendsto (fun A : ℝ => A^2 * (1/(2*τ))) atTop atTop := by
    simp only [sq]
    exact (tendsto_id.atTop_mul_atTop₀ tendsto_id).atTop_mul_const (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop L), eventually_gt_atTop (0:ℝ)] with A hl hA
  intro B t c x hB ht' hc hc' hρ hu
  have hb := zero_lt_one.trans_le hB
  have hr := radius_pos x
  have hρ' := div_pos hr hA
  have h₀ : L ≤ A*radius x := hl.trans ((mul_le_mul_of_nonneg_left hρ.1
    (sq_nonneg A)).trans_eq (by field_simp))
  let d := t*(A/B)^2
  let g := Real.sqrt (t*c)*(A/B)
  have hd : 0 ≤ d := mul_nonneg ht'.1.le (sq_nonneg _)
  have hg : g^2 = d*c := by
    rw [show g = _ from rfl, mul_pow, Real.sq_sqrt (mul_nonneg ht'.1.le hc)]
    unfold d
    ring
  have he : d*(x.b/radius x)^2*(radius x/A)^2 = t*(x.b/B)^2 := by unfold d; field_simp
  have h₁ : d+c ≤ A^2 := by
    have hs := pow_le_pow_left₀ (div_pos hA hb).le (div_le_self hA.le hB) 2
    exact (add_le_add (mul_le_mul_of_nonneg_right ht'.2 (sq_nonneg _)) hc').trans (by linarith)
  have h₂ : 64*c ≤ d*(x.b/radius x)^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hρ')).mp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ'.le hρ.2 2) (by positivity)).trans hu
  have hh := hL _ h₀ A c d g x hA rfl hc hd hg h₁ h₂
  rw [show ↑d/(A:ℂ)^2 = ↑(t/B^2) by unfold d; push_cast; field_simp,
      show ↑g/(A:ℂ) = ↑(Real.sqrt (t*c)/B) by unfold g; push_cast; field_simp] at hh
  refine hh.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
  · rw [div_le_iff₀ hρ']
    exact le_trans (le_of_eq (show (32:ℝ) = 64*τ*(1/(2*τ)) by field_simp; ring))
      (mul_le_mul_of_nonneg_left hρ.1 (by positivity))
  · have hs := mul_le_mul_of_nonneg_left ((le_div_iff₀ hτ).mp hρ.2)
      (show 0 ≤ d*(x.b/radius x)^2*(radius x/A) by positivity)
    linarith only [hs,congrArg (fun v : ℝ => τ*v) he]

end CLRT.Scale
