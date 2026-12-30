module

public import CLRT.LaplaceParts
public import CLRT.LaplaceH

/-! Uniform expansion of the acceptance probability at a trial cutoff in Lemma `lem:cal`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
namespace CLRT.Laplace

private theorem absorb (m : ℕ) {d D b : ℝ} (hd : d < D) :
    ∀ᶠ t : ℝ in atTop, ∀ c ∈ Icc (0:ℝ) b,
      (t+c/2)^m * Real.exp (-D*t) ≤ Real.exp (-t*d) := by
  have hp := sub_pos.mpr hd
  have hu : Tendsto (fun t : ℝ => (D-d)*t) atTop atTop :=
    tendsto_id.const_mul_atTop hp
  have hv : Tendsto (fun t : ℝ => (2/(D-d))^m *
      (((D-d)*t)^m * Real.exp (-((D-d)*t)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu).const_mul ((2/(D-d))^m)
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop b,
    hv.eventually (gt_mem_nhds zero_lt_one)] with t ht ht' h
  intro c hc
  change (2/(D-d))^m * (((D-d)*t)^m * Real.exp (-((D-d)*t))) < 1 at h
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h
  have ha : 0 ≤ t+c/2 := add_nonneg ht (div_nonneg hc.1 (by norm_num))
  have hb : t+c/2 ≤ 2*t := by linarith [hc.2]
  rw [show -D*t = -((D-d)*t) + -t*d by ring, Real.exp_add, ← mul_assoc]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb m) (Real.exp_pos _).le).trans h.le

/-- The regular integrand left by repeated integration by parts. -/
def A (n : ℕ) (c r : ℂ) :=
  Complex.exp (-c*r/2) * iteratedDeriv (n+1) (H n c) r

theorem A_regular (n : ℕ) : Regular Complex.slitPlane (ball 0 1) (A n) := by
  have h : Regular Complex.slitPlane (ball 0 1) (fun c r => Complex.exp (-c*r/2)) := by
    refine ⟨Complex.isOpen_slitPlane, isOpen_ball, ?_, ?_, ?_⟩
    · unfold Function.uncurry
      fun_prop
    · intro r _ c _
      exact ((analyticAt_id.neg.mul analyticAt_const).div_const).cexp
    · intro c _ r _
      exact ((analyticAt_const.mul analyticAt_id).div_const).cexp
  exact h.mul ((H_regular n).iterated (n+1))

private theorem LT_A (n : ℕ) (t c D : ℝ) :
    LT (t+c/2) D (iteratedDeriv (n+1) (H n c)) = LT t D (A n c) := by
  unfold LT A
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem LT_H (n : ℕ) {c D : ℝ} (hc : 0 < c) (hD : D ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    LT x D (H n c) = ↑(∫ r in (0:ℝ)..D, Real.exp (-x*r) * realH n c r) := by
  unfold LT
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hD.1.le]
  intro r hr
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    H_real n hc (hr.2.trans_lt hD.2)]

private theorem segment (D : ℝ) (hD : D < 1) :
    Complex.ofReal '' Icc (0:ℝ) D ⊆ ball 0 1 := by
  rintro _ ⟨r,hr,rfl⟩
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2.trans_lt hD

private theorem LT_tail {f : ℂ → ℂ} {t d D B : ℝ} (ht : 0 ≤ t)
    (hd : 0 < d) (hdD : d < D) (hD : D < 1)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hb : ∀ r ∈ Icc (0:ℝ) D, ‖f r‖ ≤ B) :
    ‖LT t D f - LT t d f‖ ≤ B * Real.exp (-t*d) := by
  let g (r : ℝ) := Complex.exp (-(t:ℂ)*r) * f r
  have hg : ContinuousOn g (Icc 0 D) :=
    ContinuousOn.mul (by fun_prop) (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun r hr => segment D hD ⟨r,hr,rfl⟩))
  have h₁ : IntervalIntegrable g volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd.le]
    exact hg.mono (Icc_subset_Icc_right hdD.le)
  have h₂ : IntervalIntegrable g volume d D := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hdD.le]
    exact hg.mono (Icc_subset_Icc_left hd.le)
  have hB := (norm_nonneg _).trans (hb d ⟨hd.le,hdD.le⟩)
  change ‖(∫ r in (0:ℝ)..D, g r) - (∫ r in (0:ℝ)..d, g r)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * Real.exp (-t*d))
    ?_).trans (mul_le_of_le_one_right (by positivity) (by rw [abs_of_pos (sub_pos.mpr hdD)]; linarith))
  rw [uIoc_of_le hdD.le]
  intro r hr
  unfold g
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_comm]
  exact mul_le_mul (hb r ⟨(hd.trans hr.1).le,hr.2⟩)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr.1.le (neg_nonpos.mpr ht)))
    (Real.exp_pos _).le hB

private theorem trial_at_D (n : ℕ) {c D t B : ℝ} (hc : 0 < c) (hD : D ∈ Ioo (0:ℝ) 1)
    (ht : 1 ≤ t) (hB : 0 < B)
    (hlead : iteratedDeriv n (H n c) 0 = G c)
    (hp : ∀ x : ℝ, 1 ≤ x →
      ‖(x:ℂ)^(n+1)*LT x D (H n c) - iteratedDeriv n (H n c) 0 -
        LT x D (iteratedDeriv (n+1) (H n c))‖ ≤ B*x^(n+1)*Real.exp (-D*x)) :
    ‖(↑(Calibration.M (chiCalibration n) c (2*t+c)) : ℂ) - G c - LT t D (A n c)‖ ≤
      (Real.exp D + B) * ((t+c/2)^(n+1) * Real.exp (-D*t)) := by
  let x := t+c/2
  have hx : 1 ≤ x := ht.trans (le_add_of_nonneg_right (by positivity))
  have h := hp x hx
  rw [hlead, LT_A n t c D] at h
  let y := (x:ℂ)^(n+1)*LT x D (H n c)
  let P := (↑(Calibration.M (chiCalibration n) c (2*t+c)) : ℂ)
  have hu : ‖P - y‖ ≤ Real.exp D * (x^(n+1) * Real.exp (-D*t)) := by
    unfold y P
    rw [LT_H n hc hD, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
    exact realH_truncated n hc.le ht hD.1
  have hv : ‖y - G c - LT t D (A n c)‖ ≤ B * (x^(n+1) * Real.exp (-D*t)) := by
    rw [← mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hB.le (pow_nonneg (zero_le_one.trans hx) _)))
    exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hD.1.le)
  rw [add_mul, show P - G c - LT t D (A n c) = P - y + (y - G c - LT t D (A n c)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

/-- Lemma `lem:cal`. Uniform expansion of conditional acceptance at trial
cutoffs in a compact positive interval. An intermediate endpoint D above
d absorbs the polynomial prefactor in the truncation and boundary errors. -/
theorem trial (n : ℕ)
    (hzero : ∀ c ∈ Complex.slitPlane, ∀ j < n, iteratedDeriv j (H n c) 0 = 0)
    (hlead : ∀ c ∈ Complex.slitPlane, iteratedDeriv n (H n c) 0 = G c)
    {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in atTop, ∀ c ∈ Icc a b,
      ‖(↑(Calibration.M (chiCalibration n) c (2*t+c)) : ℂ) - G c - LT t d (A n c)‖ ≤
        M * Real.exp (-t*d) := by
  let D := (d+1)/2
  have hdD : d < D := by unfold D; linarith [hd.2]
  have hD : D ∈ Ioo (0:ℝ) 1 :=
    ⟨hd.1.trans hdD, by unfold D; linarith [hd.2]⟩
  let K := Complex.ofReal '' Icc a b
  have hk : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK : K ⊆ Complex.slitPlane := by
    rintro _ ⟨c,hc,rfl⟩
    exact Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hc.1)
  obtain ⟨B,hB,hp⟩ := LT_parts hD (H_regular n) hk hK n (fun c hc => hzero c (hK hc))
  obtain ⟨L,hL⟩ := (hk.prod (isCompact_Icc.image Complex.continuous_ofReal)).exists_bound_of_continuousOn
    ((A_regular n).continuous.mono (Set.prod_mono hK (segment D hD.2)))
  have hl : 0 ≤ L := (norm_nonneg _).trans
    (hL (a,0) ⟨⟨a,⟨le_rfl,hab⟩,rfl⟩,⟨0,⟨le_rfl,hD.1.le⟩,Complex.ofReal_zero⟩⟩)
  refine ⟨Real.exp D + B + L, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), absorb (n+1) (b := b) hdD] with t ht hu
  intro c hc
  have hc' := ha.trans_le hc.1
  have hcK : (c:ℂ) ∈ K := ⟨c,hc,rfl⟩
  have hs := hK hcK
  have hv := (trial_at_D n hc' hD ht hB (hlead c hs) (hp _ hcK)).trans
    (mul_le_mul_of_nonneg_left (hu c ⟨hc'.le,hc.2⟩) (by positivity))
  have hw := LT_tail (zero_le_one.trans ht) hd.1 hdD hD.2 ((A_regular n).right c hs)
    (B := L) (fun r hr => hL (c,r) ⟨hcK,⟨r,hr,rfl⟩⟩)
  rw [add_mul, ← sub_add_sub_cancel _ (LT t D (A n c))]
  exact (norm_add_le _ _).trans (add_le_add hv hw)

end CLRT.Laplace
