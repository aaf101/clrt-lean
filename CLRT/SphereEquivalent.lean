module

public import CLRT.SphereLimit
public import CLRT.SphereODE
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence of the normalized spherical exponential

For `eq:Fasymptotic` use the radial differential equation. For
g(t) = exp(-t) t^p F(t²), the quantity Q = 2g + g' is positive,
dominates g, and satisfies Q' = p(p-1)g/t². The logarithmic
derivative of Q is integrable at infinity. The convergence of
Q/g to two then gives a strictly positive limit for g.

To evaluate the limit, replace the sum of the two tilted exponentials at
t = 2n by the moment integrand x^(2n). The error is bounded pointwise by
10/n times the sum at t = n. After integration and normalization the error
vanishes, and Euler's limit for the gamma function gives the constant.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace CLRT.SphereEquivalent

private def profile (f : ℝ → ℝ) (p t : ℝ) :=
  Real.exp (-t) * t ^ p * f t

private def aux (f : ℝ → ℝ) (p t : ℝ) :=
  Real.exp (-t) * t ^ p * (deriv f t + (p / t + 1) * f t)

private theorem aux_deriv {f : ℝ → ℝ} {t p : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f t) (hdd : DifferentiableAt ℝ (deriv f) t)
    (he : deriv (deriv f) t + 2 * p / t * deriv f t = f t) :
    HasDerivAt (aux f p) (p * (p - 1) / t ^ 2 * profile f p t) t := by
  have hq : HasDerivAt (fun x : ℝ => p / x + 1) ((0*t-p*1)/t^2) t :=
    ((hasDerivAt_const t p).div (hasDerivAt_id' t) ht.ne').add_const _
  have h := (((hasDerivAt_id' t).neg.exp).mul
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))).mul
    (hdd.hasDerivAt.add (hq.mul hd.hasDerivAt))
  convert h using 1
  · rfl
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, profile]
  rw [Real.rpow_sub_one ht.ne', eq_sub_of_add_eq he]
  field_simp
  ring

private theorem shift_mono {h : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, 0 < t → ∃ d, HasDerivAt h d t ∧ -(C / t ^ 2) ≤ d) :
    MonotoneOn (fun t => h t - C / t) (Ici 1) := by
  have he (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      ∃ d, HasDerivAt (fun t => h t - C / t) d t ∧ 0 ≤ d := by
    have ht' := zero_lt_one.trans_le (show 1 ≤ t from ht)
    obtain ⟨d, hder, hle⟩ := hd t ht'
    refine ⟨_, hder.sub ((hasDerivAt_const t C).div (hasDerivAt_id' t) ht'.ne'), ?_⟩
    simp only [zero_mul, zero_sub, mul_one, neg_div]
    exact sub_nonneg.mpr hle
  have hdiff : DifferentiableOn ℝ (fun t => h t - C / t) (Ici 1) :=
    fun t ht => (he t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuousOn
    (hdiff.mono interior_subset) ?_
  intro t ht
  obtain ⟨d, hder, hle⟩ := he t (interior_subset ht)
  rwa [hder.deriv]

private theorem bounded_deriv_limit {h : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ t, 0 < t → ∃ d, HasDerivAt h d t ∧ |d| ≤ C / t ^ 2) :
    ∃ l, Tendsto h atTop (𝓝 l) := by
  have h₁ := shift_mono (C := C) (h := h) (fun t ht => by
    obtain ⟨d, hder, hle⟩ := hd t ht
    exact ⟨_, hder, (abs_le.mp hle).1⟩)
  have h₂ := shift_mono (C := C) (h := fun t => -h t) (fun t ht => by
    obtain ⟨d, hder, hle⟩ := hd t ht
    exact ⟨_, hder.neg, neg_le_neg (abs_le.mp hle).2⟩)
  let v := fun t : ℝ => h (max 1 t) - C / max 1 t
  have hm : Monotone v := fun x y hxy =>
    h₁ (le_max_left 1 x) (le_max_left 1 y) (max_le_max_left 1 hxy)
  have hb : BddAbove (range v) := by
    refine ⟨h 1 + C, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : 1 ≤ max 1 x := le_max_left _ _
    have he := h₂ self_mem_Ici hx hx
    simp only [div_one] at he
    change h (max 1 x) - C / max 1 x ≤ _
    linarith only [he, div_nonneg hc (zero_le_one.trans hx)]
  have hx := (tendsto_atTop_ciSup hm hb).add
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  rw [add_zero] at hx
  refine ⟨_, hx.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp [v, max_eq_right ht]

private theorem aux_limit {f : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : ∀ t, 0 < t → 0 < f t) (hf' : ∀ t, 0 < t → 0 ≤ deriv f t)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (he : ∀ t, 0 < t → DifferentiableAt ℝ (deriv f) t ∧
      deriv (deriv f) t + 2 * p / t * deriv f t = f t) :
    ∃ l, 0 < l ∧ Tendsto (aux f p) atTop (𝓝 l) := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < profile f p t := by
    unfold profile
    have := hf t ht
    positivity
  have hle (t : ℝ) (ht : 0 < t) : profile f p t ≤ aux f p t := by
    unfold profile aux
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul, one_mul]
    linarith only [hf' t ht, mul_nonneg (div_nonneg hp ht.le) (hf t ht).le]
  have haux (t : ℝ) (ht : 0 < t) := (hpos t ht).trans_le (hle t ht)
  obtain ⟨l, hl⟩ := bounded_deriv_limit (h := fun t => Real.log (aux f p t))
    (abs_nonneg (p * (p - 1))) (fun t ht => by
      have h := aux_deriv ht (hd t ht) (he t ht).1 (he t ht).2
      refine ⟨_, h.log (haux t ht).ne', ?_⟩
      rw [abs_div, abs_mul, abs_div, abs_of_pos (hpos t ht), abs_of_pos (haux t ht),
        abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (haux t ht)]
      exact mul_le_mul_of_nonneg_left (hle t ht) (by positivity))
  refine ⟨Real.exp l, Real.exp_pos _, hl.rexp.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact Real.exp_log (haux t ht)

variable {k : ℕ}

private theorem profile_limit (j : Fin k) :
    ∃ l, 0 < l ∧ Tendsto (profile (fun t => sphereF j (t ^ 2)) (((k : ℝ) - 1) / 2))
      atTop (𝓝 l) := by
  let f := fun t : ℝ => sphereF j (t ^ 2)
  let p := ((k : ℝ) - 1) / 2
  let i : Fin (k + 2) := ⟨0, by omega⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hp : 0 ≤ p := by unfold p; linarith
  have h (t : ℝ) (ht : 0 < t) : 0 ≤ deriv f t := by
    rw [(radial_hasDerivAt j i ht).deriv]
    exact div_nonneg (mul_nonneg ht.le (sphereF_pos i (sq_nonneg t)).le) (by positivity)
  obtain ⟨l, hl, hlim⟩ := aux_limit (f := f) hp (fun _ _ => sphereF_pos j (sq_nonneg _)) h
    (fun _ ht => (radial_hasDerivAt j i ht).differentiableAt)
    (fun _ ht => by rw [show 2 * p = (k : ℝ) - 1 by unfold p; ring]; exact radial_ode j ht)
  have hx : Tendsto (fun t => deriv f t / f t) atTop (𝓝 1) := by
    apply (SphereLimit.derivative_limit j).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(radial_hasDerivAt j i ht).deriv, (sphereF_hasDerivAt j i (sq_pos_of_pos ht)).deriv]
    unfold f
    ring
  have hr := hx.add (((tendsto_const_nhds (x := p)).div_atTop tendsto_id).add_const 1)
  norm_num at hr
  refine ⟨l / 2, by positivity, (hlim.div hr two_ne_zero).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hft : 0 < f t := sphereF_pos j (sq_nonneg _)
  have hdet : 0 < deriv f t / f t + (p / t + 1) := by
    have := h t ht
    positivity
  change aux f p t / (deriv f t / f t + (p / t + 1)) = profile f p t
  rw [div_eq_iff hdet.ne']
  unfold aux profile
  field_simp

private theorem equivalent_of_limit (j : Fin k) {C : ℝ} (hC : 0 < C)
    (h : Tendsto (profile (fun t => sphereF j (t ^ 2)) (((k : ℝ) - 1) / 2))
      atTop (𝓝 C)) :
    Asymptotics.IsEquivalent atTop
      (fun t : ℝ => sphereF j (t ^ 2))
      (fun t : ℝ => C * Real.exp t * t ^ (-(((k : ℝ) - 1) / 2))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hh := h.div_const C
  rw [div_self hC.ne'] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply, profile, Real.rpow_neg ht.le, Real.exp_neg]
  field_simp

/-- The positive-constant form of `eq:Fasymptotic`, from the radial ODE. -/
theorem positive_constant (j : Fin k) :
    ∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent atTop
      (fun t : ℝ => sphereF j (t ^ 2))
      (fun t : ℝ => C * Real.exp t * t ^ (-(((k : ℝ) - 1) / 2))) := by
  obtain ⟨C, hC, h⟩ := profile_limit j
  exact ⟨C, hC, equivalent_of_limit j hC h⟩

open MeasureTheory

private def kernel (t x : ℝ) :=
  Real.exp (t * (x - 1)) + Real.exp (t * (-x - 1))

private theorem kernel_approx_pos (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    x ^ (2*n) ≤ kernel (2*n) x ∧
      kernel (2*n) x ≤ x ^ (2*n) + (10 / n) * kernel n x := by
  have h : (0 : ℝ) < n := by positivity
  let r := 1 - x
  have hr : 0 ≤ r := sub_nonneg.mpr hu
  have h₁ : x ^ (2*n) ≤ Real.exp (2 * n * (x - 1)) := by
    rw [show (2 : ℝ) * n = ↑(2*n) by push_cast; rfl, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (x - 1)]) _
  refine ⟨h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le), ?_⟩
  have h₂ : 1 - 2 * n * r ^ 2 ≤ x ^ (2*n) * Real.exp (2 * n * r) := by
    have h₀ : 0 ≤ 1 - r ^ 2 := by unfold r; nlinarith
    have hh := one_add_mul_le_pow (show -2 ≤ -(r ^ 2) by linarith) (2*n)
    push_cast at hh
    rw [show (2 : ℝ) * n = ↑(2*n) by push_cast; rfl, Real.exp_natCast_mul, ← mul_pow]
    push_cast
    apply le_trans (by linarith only [hh] : 1 - 2 * (n : ℝ) * r ^ 2 ≤ (1 + -(r ^ 2)) ^ (2*n))
    apply pow_le_pow_left₀ (by linarith)
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp r) hx
    unfold r at *
    nlinarith only [hm]
  have h₃ : 2 * n * r ^ 2 ≤ 8 / (n : ℝ) * Real.exp (n * r) := by
    have hq : (n : ℝ) * r / 2 ≤ Real.exp (n * r / 2) := by
      linarith [Real.add_one_le_exp (n * r / 2)]
    have hw := pow_le_pow_left₀ (by positivity) hq 2
    rw [← Real.exp_natCast_mul] at hw
    norm_num at hw
    rw [show 2 * ((n : ℝ) * r / 2) = n * r by ring] at hw
    rw [div_mul_eq_mul_div, le_div_iff₀ h]
    linarith
  have h₄ : Real.exp (2 * n * (x - 1)) ≤ x ^ (2*n) + 8 / n * Real.exp (n * (x - 1)) := by
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos (2 * n * r)), add_mul, mul_assoc (8 / (n : ℝ)),
      ← Real.exp_add, ← Real.exp_add,
      show 2 * n * (x - 1) + 2 * n * r = 0 by unfold r; ring,
      show n * (x - 1) + 2 * n * r = n * r by unfold r; ring, Real.exp_zero]
    linarith
  have h₅ : Real.exp (2 * n * (-x - 1)) ≤ 2 / n * Real.exp (n * (-x - 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h]
    have hh : (n : ℝ) ≤ 2 * Real.exp (-(n * (-x - 1))) := by
      nlinarith only [h, Real.add_one_le_exp (-(n * (-x - 1))), mul_nonneg h.le hx]
    apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  unfold kernel
  have hx₁ := mul_nonneg (show 0 ≤ 1 / (n : ℝ) by positivity) (Real.exp_pos (n * (x - 1))).le
  have hx₂ := mul_nonneg (show 0 ≤ 1 / (n : ℝ) by positivity) (Real.exp_pos (n * (-x - 1))).le
  simp only [div_eq_mul_inv] at *
  linarith only [h₄, h₅, hx₁, hx₂]

private theorem kernel_approx (n : ℕ) (hn : 0 < n) (x : ℝ) (hu : |x| ≤ 1) :
    x ^ (2*n) ≤ kernel (2*n) x ∧
      kernel (2*n) x ≤ x ^ (2*n) + (10 / n) * kernel n x := by
  rcases le_total 0 x with h | h
  · exact kernel_approx_pos n hn x h (abs_le.mp hu).2
  have he (t : ℝ) : kernel t (-x) = kernel t x := by simp [kernel, add_comm]
  simpa only [he, (even_two_mul n).neg_pow] using
    kernel_approx_pos n hn (-x) (neg_nonneg.mpr h) (neg_le.mp (abs_le.mp hu).1)

private theorem coord (j : Fin k) :
    ∀ᵐ u ∂directions k, |u j| ≤ 1 := by
  filter_upwards [directions_unit j] with u hu
  have he : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
  nlinarith [sq_abs (u j)]

private theorem real_integral (j : Fin k) (t : ℝ) :
    (∫ u, Real.exp (t * u j) ∂directions k) = sphereF j (t ^ 2) := by
  apply Complex.ofReal_injective
  rw [← sphereEntire_real j (sq_nonneg t), Complex.ofReal_pow, SphereLimit.complexIntegral j,
    ← integral_complex_ofReal]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul]

private theorem int_exp (j : Fin k) (t : ℝ) :
    Integrable (fun u => Real.exp (t * u j)) (directions k) :=
  Integrable.of_integral_ne_zero (by rw [real_integral]; exact (sphereF_pos j (sq_nonneg t)).ne')

private theorem kernel_integral (j : Fin k) (t : ℝ) :
    (∫ u, kernel t (u j) ∂directions k) = 2 * Real.exp (-t) * sphereF j (t ^ 2) := by
  have h (x : ℝ) : kernel t x = Real.exp (-t) * (Real.exp (t * x) + Real.exp (-t * x)) := by
    unfold kernel
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_add (int_exp j t) (int_exp j (-t)), real_integral,
    real_integral, neg_sq]
  ring

private theorem kernel_sandwich (j : Fin k) {n : ℕ} (hn : 0 < n) :
    sphereMoment j n ≤ 2 * Real.exp (-(2 * n)) * sphereF j ((2*n) ^ 2) ∧
      2 * Real.exp (-(2 * n)) * sphereF j ((2*n) ^ 2) ≤
        sphereMoment j n + (10 / n) * (2 * Real.exp (-n) * sphereF j (n ^ 2)) := by
  have hi (t : ℝ) : Integrable (fun u => kernel t (u j)) (directions k) :=
    Integrable.of_integral_ne_zero (by
      rw [kernel_integral]
      exact (mul_pos (mul_pos two_pos (Real.exp_pos _)) (sphereF_pos _ (sq_nonneg _))).ne')
  have hm : Integrable (fun u => u j ^ (2*n)) (directions k) := by
    refine Integrable.of_bound ((measurable_pi_apply j).pow_const _).aestronglyMeasurable 1 ?_
    filter_upwards [coord j] with u hu
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hu
  rw [← kernel_integral, ← kernel_integral, ← integral_const_mul, sphereMoment,
    ← integral_add hm ((hi n).const_mul _)]
  constructor
  · apply integral_mono_ae hm (hi _)
    filter_upwards [coord j] with u hu
    exact (kernel_approx n hn _ hu).1
  · apply integral_mono_ae (hi _) (hm.add ((hi n).const_mul _))
    filter_upwards [coord j] with u hu
    exact (kernel_approx n hn _ hu).2

private theorem moment_limit (j : Fin k) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (((k : ℝ) - 1) / 2) * sphereMoment j (n+1))
      atTop (𝓝 (Real.Gamma (k / 2) / Real.sqrt Real.pi)) := by
  let p := ((k : ℝ) - 1) / 2
  have h := (Real.GammaSeq_tendsto_Gamma (k / 2)).div
    (Real.GammaSeq_tendsto_Gamma (1 / 2)) (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [Real.Gamma_one_half_eq] at h
  have hr : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ p) atTop (𝓝 1) := by
    have ha := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_add 1
    rw [add_zero] at ha
    simpa using ha.rpow_const (p := p) (Or.inl one_ne_zero)
  have hl := hr.mul h
  rw [one_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hne : (0 : ℝ) < n := by positivity
  have hp : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hfac : (0 : ℝ) < n.factorial := by positivity
  rw [sphere_even_moment, show (1 : ℝ) + 1 / n = (n + 1) / n by field_simp,
    Real.div_rpow (by positivity) hne.le, show p = (k : ℝ) / 2 - 1 / 2 by unfold p; ring,
    Real.rpow_sub hne]
  rw [Pi.div_apply]
  unfold Real.GammaSeq rising
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have h₁ : 0 < ∏ i ∈ Finset.range (n+1), (1 / 2 + (i : ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have h₂ : 0 < ∏ i ∈ Finset.range (n+1), ((k : ℝ) / 2 + i) :=
    Finset.prod_pos (fun _ _ => by positivity)
  field_simp

private theorem determine_constant (j : Fin k) {C : ℝ}
    (h : Tendsto (profile (fun t => sphereF j (t ^ 2)) (((k : ℝ) - 1) / 2))
      atTop (𝓝 C)) :
    C = (2 : ℝ) ^ (((k : ℝ) - 3) / 2) * Real.Gamma (k / 2) / Real.sqrt Real.pi := by
  let p := ((k : ℝ) - 1) / 2
  let f := fun t : ℝ => sphereF j (t ^ 2)
  let t := fun n : ℕ => (n : ℝ) + 1
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n => (2 / ((2 : ℝ) ^ p)) * profile f p (2 * t n))
      atTop (𝓝 (2 / ((2 : ℝ) ^ p) * C)) :=
    (h.comp (ht.const_mul_atTop two_pos)).const_mul _
  have hb : Tendsto (fun n => 10 / t n * (2 * profile f p (t n))) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (10 : ℝ))).div_atTop ht).mul
      ((h.comp ht).const_mul 2)
    simpa only [Function.comp_def, zero_mul] using hh
  have he (n : ℕ) : (2 / ((2 : ℝ) ^ p)) * profile f p (2 * t n) =
      t n ^ p * (2 * Real.exp (-(2 * t n)) * sphereF j ((2 * t n) ^ 2)) := by
    have htn : 0 ≤ t n := by unfold t; positivity
    unfold profile f
    rw [Real.mul_rpow (by positivity) htn]
    field_simp
  have hm := moment_limit j
  have hl : Real.Gamma (k / 2) / Real.sqrt Real.pi ≤ 2 / ((2 : ℝ) ^ p) * C := by
    apply le_of_tendsto_of_tendsto' hm ha
    intro n
    have h₁ := (kernel_sandwich j (Nat.succ_pos n)).1
    rw [Nat.cast_succ] at h₁
    rw [he]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hu : 2 / ((2 : ℝ) ^ p) * C ≤ Real.Gamma (k / 2) / Real.sqrt Real.pi + 0 := by
    apply le_of_tendsto_of_tendsto' ha (hm.add hb)
    intro n
    have h₂ := (kernel_sandwich j (Nat.succ_pos n)).2
    rw [Nat.cast_succ] at h₂
    rw [he]
    apply (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ t n ^ p by unfold t; positivity)).trans_eq
    unfold t p profile f
    ring
  rw [add_zero] at hu
  have hh := le_antisymm hu hl
  rw [show ((k : ℝ) - 3) / 2 = p - 1 by unfold p; ring, Real.rpow_sub_one two_ne_zero]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)] at hh
  rw [div_mul_eq_mul_div]
  field_simp at hh ⊢
  linarith

/-- The exact leading coefficient of the normalized profile in `eq:Fasymptotic`.
The radial ODE guarantees a finite positive limit. To identify the limit, compare
the exponential kernel with the even moments and apply Euler's gamma limit. -/
theorem normalized_limit (j : Fin k) :
    Tendsto (fun t : ℝ => Real.exp (-t) * t ^ (((k : ℝ) - 1) / 2) * sphereF j (t ^ 2))
      atTop (𝓝 ((2 : ℝ) ^ (((k : ℝ) - 3) / 2) * Real.Gamma (k / 2) / Real.sqrt Real.pi)) := by
  obtain ⟨C, _, h⟩ := profile_limit j
  rwa [← determine_constant j h]

/-- Equation `eq:Fasymptotic` with the paper's explicit gamma constant.
The argument applies to any nonempty finite dimension, including k = 1. -/
theorem sphereF_equivalent (j : Fin k) :
    Asymptotics.IsEquivalent atTop
      (fun t : ℝ => sphereF j (t ^ 2))
      (fun t : ℝ =>
        ((2 : ℝ) ^ (((k : ℝ) - 3) / 2) * Real.Gamma (k / 2) / Real.sqrt Real.pi) *
          Real.exp t * t ^ (-(((k : ℝ) - 1) / 2))) := by
  obtain ⟨C, hC, h⟩ := profile_limit j
  rw [← determine_constant j h]
  exact equivalent_of_limit j hC h

end CLRT.SphereEquivalent

end
