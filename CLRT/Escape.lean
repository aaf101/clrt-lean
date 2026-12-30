module

public import CLRT.Separation
public import Mathlib.Probability.Distributions.Gaussian.Real

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CLRT

open Set Filter Metric
open scoped Topology ComplexConjugate

section Interpolation

-- The pole argument in Appendix E only needs interpolation at zero.
-- This rational map sends -8 to zero and the inner circle to a subset
-- of [η, 2η], with the whole annulus still in the original disk.
private noncomputable def slitMap (η : ℝ) (z : ℂ) : ℂ :=
  (η : ℂ) / 48 * (65 + 8 * (z + z⁻¹))

private lemma slit_zero (η : ℝ) : slitMap η (-8) = 0 := by
  norm_num [slitMap]

private lemma slit_inner {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Icc η (2 * η), slitMap η z = t := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  refine ⟨η / 48 * (65 + 8 * (2 * z.re)), ?_, ?_⟩
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hr.1 hη.le,
      mul_le_mul_of_nonneg_left hr.2 hη.le]
  · unfold slitMap
    rw [Complex.inv_eq_conj hz, Complex.add_conj]
    push_cast
    ring

private def ringDomain : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 512}

private lemma ring_ne_zero {z : ℂ} (hz : z ∈ ringDomain) : z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz.1)

private lemma slit_image {η : ℝ} (hη : 0 < η) :
    MapsTo (slitMap η) ringDomain (closedBall 0 (200 * η)) := by
  intro z hz
  have hi : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz.1
  have hs : ‖z + z⁻¹‖ ≤ 513 := (norm_add_le _ _).trans (by linarith [hz.2])
  have ht : ‖(65 : ℂ) + 8 * (z + z⁻¹)‖ ≤ 4169 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    linarith
  rw [mem_closedBall, dist_zero_right, slitMap, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hη.le]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left ht hη.le]

private lemma ring_closed : IsClosed ringDomain :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private lemma ring_frontier {z : ℂ} (hz : z ∈ frontier ringDomain) :
    ‖z‖ = 1 ∨ ‖z‖ = 512 := by
  have h : z ∈ ringDomain := ring_closed.closure_eq ▸ frontier_subset_closure hz
  by_contra! hn
  have ho : IsOpen {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 512} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hs : {x : ℂ | 1 < ‖x‖ ∧ ‖x‖ < 512} ⊆ ringDomain := fun _ hx => ⟨hx.1.le, hx.2.le⟩
  exact hz.2 (interior_maximal hs ho ⟨lt_of_le_of_ne h.1 hn.1.symm, lt_of_le_of_ne h.2 hn.2⟩)

private lemma slit_diff (η : ℝ) : DifferentiableOn ℂ (slitMap η) ringDomain := by
  have hi : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) ringDomain :=
    differentiableOn_id.inv (fun _ hz => ring_ne_zero hz)
  exact (differentiableOn_const _).mul ((differentiableOn_const _).add
    ((differentiableOn_const _).mul (differentiableOn_id.add hi)))

private lemma annular_bound {η m : ℝ} (hη : 0 < η) (f : ℂ → ℂ) (n : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall 0 (200 * η)))
    (hsmall : ∀ t ∈ Icc η (2 * η), ‖f t‖ ≤ m)
    (hbig : ∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖f w‖ ≤ m * 512 ^ n) :
    ‖f 0‖ ≤ m * 8 ^ n := by
  let H (z : ℂ) := f (slitMap η z) / z ^ n
  have hb : Bornology.IsBounded ringDomain := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 512)).subset ?_
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact hz.2
  have hdiff : DiffContOnCl ℂ H ringDomain := by
    apply DifferentiableOn.diffContOnCl
    rw [ring_closed.closure_eq]
    exact (hd.comp (slit_diff η) (slit_image hη)).div (differentiableOn_id.pow n)
      (fun _ hz => pow_ne_zero _ (ring_ne_zero hz))
  have hfront (z : ℂ) (hz : z ∈ frontier ringDomain) : ‖H z‖ ≤ m := by
    unfold H
    rw [norm_div, norm_pow]
    rcases ring_frontier hz with hi | ho
    · obtain ⟨t, ht, hzt⟩ := slit_inner hη hi
      rw [hi, one_pow, div_one, hzt]
      exact hsmall t ht
    · have hr : z ∈ ringDomain := ring_closed.closure_eq ▸ frontier_subset_closure hz
      rw [ho, div_le_iff₀ (by positivity)]
      exact hbig _ (slit_image hη hr)
  have h8 : (-8 : ℂ) ∈ ringDomain := by
    change 1 ≤ ‖(-8 : ℂ)‖ ∧ ‖(-8 : ℂ)‖ ≤ 512
    norm_num
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hdiff hfront (subset_closure h8)
  unfold H at h
  rw [slit_zero, norm_div, norm_pow, norm_neg, Complex.norm_ofNat] at h
  exact (div_le_iff₀ (by positivity : 0 < (8 : ℝ) ^ n)).mp h

/-- Point version of the interpolation argument `eq:interp` needed in
`sec:derivative`. A rational change of variable adapted to the origin
and the maximum modulus principle give the bound without invoking
a three-circles theorem. The resulting exponent at zero is 8/3. -/
theorem interpolate_at_zero {η A K : ℝ} (hη : 0 < η) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 (200 * η)))
    (hsmall : ∀ t ∈ Icc η (2 * η), ‖f t‖ ≤ K / A ^ 4)
    (hbig : ∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖f w‖ ≤ K) :
    ‖f 0‖ ^ 3 * A ^ 8 ≤ 512 * K ^ 3 := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (one_le_pow₀ hA (n := 4))
    (by norm_num : (1 : ℝ) < 512)
  have hout (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (200 * η)) :
      ‖f w‖ ≤ K / A ^ 4 * 512 ^ (n + 1) := by
    refine (hbig _ hw).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hhi.le hK
  have h0 := annular_bound hη f (n + 1) hd hsmall hout
  have hp : ((8 : ℝ) ^ (n + 1)) ^ 3 ≤ 512 * A ^ 4 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (8 : ℝ) ^ 3 = 512 by norm_num, pow_succ,
      mul_comm]
    exact mul_le_mul_of_nonneg_left hlo (by norm_num)
  calc
    _ ≤ (K / A ^ 4 * 8 ^ (n + 1)) ^ 3 * A ^ 8 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h0 3) (by positivity)
    _ = (K / A ^ 4) ^ 3 * (8 ^ (n + 1)) ^ 3 * A ^ 8 := by rw [mul_pow]
    _ ≤ (K / A ^ 4) ^ 3 * (512 * A ^ 4) * A ^ 8 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (by positivity)
    _ = _ := by field_simp

end Interpolation

section Pole

/-- The holomorphic comparator B from `sec:derivative`. The second argument
of G is the critical value and the first argument is κ. -/
noncomputable def poleComparator (A c₁ : ℝ) (c : ℂ) (G : ℂ → ℂ → ℂ) (κ : ℂ) : ℂ :=
  κ * G κ c + (c₁ : ℂ) / (A : ℂ) ^ 2 * deriv (G κ) c

private lemma scaled_pole_bound {η A K : ℝ} (hη : 0 < η) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (c₁ : ℝ) (c : ℂ) (G : ℂ → ℂ → ℂ)
    (hd : DifferentiableOn ℂ (poleComparator A c₁ c G) (closedBall 0 (200 * η)))
    (hsmall : ∀ t ∈ Icc η (2 * η), ‖poleComparator A c₁ c G t‖ ≤ K / A ^ 4)
    (hbig : ∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖poleComparator A c₁ c G w‖ ≤ K) :
    ‖(c₁ : ℂ) * deriv (G 0) c‖ ^ 3 ≤ 512 * K ^ 3 / A ^ 2 := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have h := interpolate_at_zero hη hA hK _ hd hsmall hbig
  rw [poleComparator, zero_mul, zero_add, div_mul_eq_mul_div, norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hAp.le] at h
  rw [le_div_iff₀ (by positivity)]
  convert h using 1
  field_simp

/-- Final analytic implication of `sec:derivative`. Uniform boundedness
on the disk and the fourth-order segment estimate force every limit in
`eq:pole-derivative` to be zero when the calibration coefficient is nonzero. -/
theorem pole_limit_eq_zero {η K c₁ : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (hc₁ : c₁ ≠ 0)
    (c : ℂ) (A : ℕ → ℝ) (G : ℕ → ℂ → ℂ → ℂ) (hA : Tendsto A atTop atTop)
    (hdisc : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (poleComparator (A n) c₁ c (G n)) (closedBall 0 (200 * η)) ∧
      (∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖poleComparator (A n) c₁ c (G n) w‖ ≤ K))
    (hseg : ∀ᶠ n in atTop, ∀ t ∈ Icc η (2 * η),
      ‖poleComparator (A n) c₁ c (G n) t‖ ≤ K / (A n) ^ 4)
    {d : ℂ} (hd : Tendsto (fun n => deriv (G n 0) c) atTop (𝓝 d)) : d = 0 := by
  have hpow : Tendsto (fun n => A n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ (0 : ℕ))).comp hA
  have hsmall := hpow.const_div_atTop (512 * K ^ 3)
  have hleft := ((tendsto_const_nhds (x := (c₁ : ℂ))).mul hd).norm.pow 3
  have hzero : ‖(c₁ : ℂ) * d‖ ^ 3 ≤ 0 := by
    refine le_of_tendsto_of_tendsto hleft hsmall ?_
    filter_upwards [hA.eventually (eventually_ge_atTop 1), hdisc, hseg] with n hn hb hs
    exact scaled_pole_bound hη hn hK c₁ c (G n) hb.1 hs hb.2
  by_contra hne
  have hp : 0 < ‖(c₁ : ℂ) * d‖ :=
    norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc₁) hne)
  exact (pow_pos hp 3).not_ge hzero

private lemma segment_bound {η A K : ℝ} (hη : 0 < η) (hr : 200 * η ≤ 1)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (c₁ : ℝ) (c : ℂ) (G : ℂ → ℂ → ℂ)
    (t : ℝ) (ht : t ∈ Icc η (2 * η)) (u : ℂ)
    (hD : ‖deriv (G t) c‖ ≤ K)
    (hsmall : ‖G t u‖ ≤ K / A ^ 4)
    (hcal : ‖(t : ℂ) * (u - c) - (c₁ : ℂ) / (A : ℂ) ^ 2‖ ≤ K / A ^ 4)
    (htay : ‖G t u - G t c - (u - c) * deriv (G t) c‖ ≤ K / A ^ 4) :
    ‖poleComparator A c₁ c G t‖ ≤ (2 * K + K ^ 2) / A ^ 4 := by
  let R := G t u - G t c - (u - c) * deriv (G t) c
  let E := (t : ℂ) * (u - c) - (c₁ : ℂ) / (A : ℂ) ^ 2
  have htn : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hη.le.trans ht.1)]
    linarith [ht.2]
  have hid : poleComparator A c₁ c G t =
      (t : ℂ) * (G t u - R) - E * deriv (G t) c := by
    unfold poleComparator E R
    ring
  rw [hid]
  calc
    _ ≤ ‖(t : ℂ) * (G t u - R)‖ + ‖E * deriv (G t) c‖ := norm_sub_le _ _
    _ ≤ 1 * (K / A ^ 4 + K / A ^ 4) + (K / A ^ 4) * K := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul htn ((norm_sub_le _ _).trans (add_le_add hsmall htay))
        (norm_nonneg _) zero_le_one) (mul_le_mul hcal hD (norm_nonneg _) (by positivity))
    _ = _ := by ring

private lemma disk_bound {η A K c₁ : ℝ} (hr : 200 * η ≤ 1)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hc₁ : |c₁| ≤ K) (c : ℂ) (G : ℂ → ℂ → ℂ)
    (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (200 * η))
    (hG : ‖G w c‖ ≤ K) (hD : ‖deriv (G w) c‖ ≤ K) :
    ‖poleComparator A c₁ c G w‖ ≤ 2 * K + K ^ 2 := by
  have hwn : ‖w‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right] at hw
    exact hw.trans hr
  have hcn : ‖(c₁ : ℂ) / (A : ℂ) ^ 2‖ ≤ K := by
    rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (zero_le_one.trans hA)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hA)).trans hc₁
  unfold poleComparator
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hwn hG (norm_nonneg _) zero_le_one)
    (mul_le_mul hcn hD (norm_nonneg _) hK)).trans (by nlinarith)

/-- The disk estimates, calibration expansion and Taylor remainder used
in `sec:derivative`. The segment is fixed and its critical value is
evaluated at the argument A²t. All bounds share one enlarged constant. -/
structure PoleEstimates (A : ℕ → ℝ) (G : ℕ → ℂ → ℂ → ℂ) (C : ℝ → ℂ)
    (c : ℂ) (c₁ η K : ℝ) : Prop where
  eta_pos : 0 < η
  radius : 200 * η ≤ 1
  coeff : |c₁| ≤ K
  scale : Tendsto A atTop atTop
  disk : ∀ᶠ n in atTop,
    DifferentiableOn ℂ (fun w => G n w c) (closedBall 0 (200 * η)) ∧
    DifferentiableOn ℂ (fun w => deriv (G n w) c) (closedBall 0 (200 * η)) ∧
    ∀ w ∈ closedBall (0 : ℂ) (200 * η), ‖G n w c‖ ≤ K ∧ ‖deriv (G n w) c‖ ≤ K
  segment : ∀ᶠ n in atTop, ∀ t ∈ Icc η (2 * η),
    let u := C (A n ^ 2 * t)
    ‖G n t u‖ ≤ K / A n ^ 4 ∧
    ‖(t : ℂ) * (u - c) - (c₁ : ℂ) / (A n : ℂ) ^ 2‖ ≤ K / A n ^ 4 ∧
    ‖G n t u - G n t c - (u - c) * deriv (G n t) c‖ ≤ K / A n ^ 4

/-- The contradiction in `sec:derivative` before invoking the nonzero
limit of `eq:pole-derivative`. A calibration coefficient different from
zero forces the derivative limit to vanish. -/
theorem PoleEstimates.limit_eq_zero {A : ℕ → ℝ} {G : ℕ → ℂ → ℂ → ℂ} {C : ℝ → ℂ}
    {c d : ℂ} {c₁ η K : ℝ} (h : PoleEstimates A G C c c₁ η K) (hc₁ : c₁ ≠ 0)
    (hd : Tendsto (fun n => deriv (G n 0) c) atTop (𝓝 d)) : d = 0 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans h.coeff
  refine pole_limit_eq_zero (K := 2 * K + K ^ 2) h.eta_pos (by positivity)
    hc₁ c A G h.scale ?_ ?_ hd
  · filter_upwards [h.scale.eventually (eventually_ge_atTop 1), h.disk] with n hn hb
    refine ⟨?_, fun w hw => disk_bound h.radius hn hK h.coeff c (G n) w hw
      (hb.2.2 w hw).1 (hb.2.2 w hw).2⟩
    exact (differentiableOn_id.mul hb.1).add
      ((differentiableOn_const ((c₁ : ℂ) / (A n : ℂ) ^ 2)).mul hb.2.1)
  · filter_upwards [h.scale.eventually (eventually_ge_atTop 1), h.disk, h.segment]
      with n hn hb hs
    intro t ht
    have ht' : (t : ℂ) ∈ closedBall (0 : ℂ) (200 * η) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (h.eta_pos.le.trans ht.1)]
      linarith [ht.2, h.eta_pos]
    exact segment_bound h.eta_pos h.radius hn hK c₁ c (G n) t ht _
      (hb.2.2 t ht').2 (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2

end Pole

section Profile

private lemma root_real {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    Complex.sqrt ((c : ℂ) / τ) = (Real.sqrt (c / τ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos hc hτ).le, Complex.ofReal_div]
  unfold Complex.sqrt
  norm_num

private lemma pole_chain {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {V : ℂ → ℂ}
    (hV : DifferentiableAt ℂ V (Real.sqrt (c / τ) : ℂ)) :
    deriv (fun z : ℂ => 2 * (τ : ℂ) * V (Complex.sqrt (z / τ))) (c : ℂ) =
      deriv V (Real.sqrt (c / τ) : ℂ) / (Real.sqrt (c / τ) : ℂ) := by
  have hs : (c : ℂ) / τ ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_div, Complex.ofReal_mem_slitPlane]
    exact div_pos hc hτ
  rw [← root_real hc hτ] at hV ⊢
  have hrt := (Complex.hasDerivAt_sqrt hs).comp (c : ℂ)
    ((hasDerivAt_id' (c : ℂ)).div_const (τ : ℂ))
  have h := (hV.hasDerivAt.comp (c : ℂ) hrt).const_mul (2 * (τ : ℂ))
  refine h.deriv.trans ?_
  have ht : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [show (-1 / 2 : ℂ) = -(2 : ℂ)⁻¹ by norm_num, Complex.cpow_neg]
  unfold Complex.sqrt
  rw [div_eq_mul_inv (deriv V _)]
  field_simp

/-- First-eigenfunction properties of `eq:profile` at t = 1 and the
differential equation in `sec:angles`. -/
structure FirstProfile (r : ℝ) (V : ℂ → ℂ) (f : ℝ → ℝ) (lam K : ℝ) : Prop where
  radius : 0 < r
  eigenvalue : 0 < lam
  normalizer : K ≠ 0
  positive : ∀ x ∈ Ioo 0 r, 0 < f x
  endpoint : f r = 0
  left : deriv f 0 = 0
  right : DifferentiableAt ℝ f r
  flux : ∀ x ∈ Icc 0 r, HasDerivAt (fun y => Real.exp (-(y ^ 2) / 2) * deriv f y)
    (-2 * lam * Real.exp (-(x ^ 2) / 2) * f x) x
  analytic : DifferentiableAt ℂ V (r : ℂ)
  profile : ∀ x ∈ Icc 0 r, V x = ((K * Real.exp (-(x ^ 2) / 2) * f x : ℝ) : ℂ)

variable {r lam K : ℝ} {V : ℂ → ℂ} {f : ℝ → ℝ}

private lemma endpoint_simple (h : FirstProfile r V f lam K) : deriv f r ≠ 0 := by
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope
    (fun y => Real.exp (-(y ^ 2) / 2) * deriv f y)
    (fun y => -2 * lam * Real.exp (-(y ^ 2) / 2) * f y) h.radius
    (fun y hy => (h.flux y hy).continuousAt.continuousWithinAt)
    (fun y hy => h.flux y (Ioo_subset_Icc_self hy))
  intro hz
  rw [hz, h.left, mul_zero, mul_zero, sub_zero, zero_div] at heq
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.eigenvalue.ne')
    (Real.exp_ne_zero _)) (h.positive x hx).ne') heq

/-- Simplicity at the boundary, needed for `eq:pole-derivative`.
The weighted derivative cannot vanish at both endpoints since its
derivative is strictly negative throughout the interior. -/
theorem FirstProfile.deriv_ne_zero (h : FirstProfile r V f lam K) :
    deriv V (r : ℂ) ≠ 0 := by
  have hω := (((hasDerivAt_id' r).fun_pow 2).fun_neg.div_const 2).exp
  have hg := ((hω.const_mul K).fun_mul h.right.hasDerivAt).ofReal_comp
  have hmem : r ∈ Icc 0 r := right_mem_Icc.mpr h.radius.le
  have hu := (uniqueDiffOn_Icc h.radius).uniqueDiffWithinAt hmem
  have hv := h.analytic.hasDerivAt.comp_ofReal.hasDerivWithinAt.derivWithin hu
  have he := (hg.hasDerivWithinAt.congr h.profile (h.profile r hmem)).derivWithin hu
  rw [← hv, he, h.endpoint, mul_zero, zero_add]
  exact Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero h.normalizer (Real.exp_ne_zero _)) (endpoint_simple h))

/-- Appendix E, `eq:pole-derivative`. Local uniform convergence of the
slice at κ = 0 determines the limiting derivative by Cauchy's formula.
The first profile makes this limit nonzero. -/
theorem pole_derivative {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hprofile : FirstProfile (Real.sqrt (c / τ)) V f lam K)
    {G : ℕ → ℂ → ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hcU : (c : ℂ) ∈ U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (G n 0) U)
    (hlim : TendstoLocallyUniformlyOn (fun n => G n 0)
      (fun z : ℂ => 2 * (τ : ℂ) * V (Complex.sqrt (z / τ))) atTop U) :
    let R : ℂ := Real.sqrt (c / τ)
    Tendsto (fun n => deriv (G n 0) c) atTop (𝓝 (deriv V R / R)) ∧ deriv V R / R ≠ 0 := by
  have hh := (hlim.deriv hd ho).tendsto_at hcU
  rw [pole_chain hc hτ hprofile.analytic] at hh
  exact ⟨hh, div_ne_zero hprofile.deriv_ne_zero (Complex.ofReal_ne_zero.mpr hprofile.radius.ne')⟩

/-- The incompatibility used at the end of `sec:derivative`.
For k ≥ 2 the coefficient (k−1)c is strictly positive, so the pole
estimates preclude convergence to the leading eigenfunction profile. -/
theorem no_calibrated_profile {c τ : ℝ} (k : ℕ) (hk : 2 ≤ k)
    (hc : 0 < c) (hτ : 0 < τ) (hprofile : FirstProfile (Real.sqrt (c / τ)) V f lam K)
    {A : ℕ → ℝ} {G : ℕ → ℂ → ℂ → ℂ} {C : ℝ → ℂ} {η M : ℝ}
    (h : PoleEstimates A G C c (((k : ℝ) - 1) * c) η M)
    {U : Set ℂ} (ho : IsOpen U) (hcU : (c : ℂ) ∈ U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (G n 0) U)
    (hlim : TendstoLocallyUniformlyOn (fun n => G n 0)
      (fun z : ℂ => 2 * (τ : ℂ) * V (Complex.sqrt (z / τ))) atTop U) : False := by
  have hreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc₁ : ((k : ℝ) - 1) * c ≠ 0 := mul_ne_zero (by linarith) hc.ne'
  obtain ⟨hl, hn⟩ := pole_derivative hc hτ hprofile ho hcU hd hlim
  exact hn (h.limit_eq_zero hc₁ hl)

end Profile

section Objective

open MeasureTheory

variable {Ω Θ Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q] {μ : Measure Ω}
    {q : Ω → Q} {α : ℝ} {D : Set Ω} {φ : Ω → ℝ}

/-- `eq:objective`. A common L¹ bound on the entire set of feasible values. -/
theorem objective_bounds_aux (hφ : φ ∈ calibratedTests μ q α D φ)
    (W : Lp ℝ 1 μ) :
    let S := (fun ψ : Ω → ℝ => ∫ x, (ψ x - φ x) * W x ∂μ) '' calibratedTests μ q α D φ
    0 ∈ S ∧ ∀ y ∈ S, y ≤ ‖W‖ := by
  constructor
  · exact ⟨φ, hφ, by simp⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    have hn (x : Ω) : ‖ψ x - φ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hψ.2.1 x).1, (hψ.2.1 x).2, (hφ.2.1 x).1, (hφ.2.1 x).2]
    have hi := memLp_one_iff_integrable.mp (Lp.memLp W)
    have hit := hi.bdd_mul (hψ.1.sub hφ.1).aestronglyMeasurable (Filter.Eventually.of_forall hn)
    rw [L1.norm_eq_integral_norm]
    refine integral_mono hit hi.norm ?_
    intro x
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn x)))

/-- Nonnegativity and finiteness of H in `eq:objective`. The reference
test gives zero, and the L¹ norm of W is a common upper bound. -/
theorem momentObjective_bounds (hφ : φ ∈ calibratedTests μ q α D φ)
    (B : Θ → Lp ℝ 1 μ) (ρ : FinitePrior Θ) :
    momentObjective μ (calibratedTests μ q α D φ) φ B ρ ∈
      Icc 0 ‖∑ i, ρ.weight i • B i‖ := by
  obtain ⟨hz, hu⟩ := objective_bounds_aux hφ (∑ i, ρ.weight i • B i)
  exact ⟨le_csSup ⟨_, hu⟩ hz, csSup_le ⟨0, hz⟩ hu⟩

private lemma inf_pos_iff_no_seq {I : Type*} [Nonempty I] (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (0 < ⨅ i, g i) ↔ ¬ ∃ u : ℕ → I, Tendsto (fun n => g (u n)) atTop (𝓝 0) := by
  have hb : BddBelow (range g) := ⟨0, forall_mem_range.mpr hg⟩
  constructor
  · rintro h ⟨u, hu⟩
    exact h.not_ge (ge_of_tendsto hu (Filter.Eventually.of_forall fun n => ciInf_le hb (u n)))
  · intro h
    by_contra! hn
    have he : sInf (range g) = 0 := le_antisymm hn (le_ciInf hg)
    obtain ⟨v, _, hv, hr⟩ := exists_seq_tendsto_sInf (range_nonempty g) hb
    choose u hu using hr
    rw [he] at hv
    exact h ⟨u, (show (fun n => g (u n)) = v from funext hu).symm ▸ hv⟩

/-- Start and end of the contradiction proof of `lem:positive`. For the
actual constrained objective, positivity of the infimum is equivalent to
excluding every sequence of finite priors with vanishing normalized gain. -/
theorem positive_dual_iff_no_vanishing [Nonempty Θ]
    (hφ : φ ∈ calibratedTests μ q α D φ) (B : Θ → Lp ℝ 1 μ) (a b : Θ → ℝ) (τ : ℝ) :
    let ratio := fun ρ : FinitePrior Θ =>
      momentObjective μ (calibratedTests μ q α D φ) φ B ρ /
        tiltNormalizer (fun i => Real.exp (τ * (a i ^ 2 + b i ^ 2) / 2)) ρ
    (0 < ⨅ ρ, ratio ρ) ↔
      ¬ ∃ u : ℕ → FinitePrior Θ, Tendsto (fun n => ratio (u n)) atTop (𝓝 0) := by
  classical
  let i := Classical.choice (inferInstance : Nonempty Θ)
  have : Nonempty (FinitePrior Θ) := ⟨⟨{i}, fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  apply inf_pos_iff_no_seq
  intro ρ
  exact div_nonneg (momentObjective_bounds hφ B ρ).1
    (Finset.sum_nonneg fun j _ => mul_nonneg (ρ.nonneg j) (Real.exp_pos _).le)

end Objective

section Dyadic

private lemma previous_scale_bound {s : ℝ → ℝ} {M : ℝ} {j : ℕ}
    (hs : 0 < s (2 ^ (j + 1)))
    (hm : s (2 ^ j) / ((2 : ℝ) ^ j) ^ M ≤
      s (2 ^ (j + 1)) / ((2 : ℝ) ^ (j + 1)) ^ M) :
    s (2 ^ (j + 1) / 2) / s (2 ^ (j + 1)) ≤ (2 : ℝ) ^ (-M) := by
  have hj : 0 < ((2 : ℝ) ^ j) ^ M := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (2 : ℝ) ^ M := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_div_iff₀ hj (Real.rpow_pos_of_pos (by positivity) M)] at hm
  rw [show (2 : ℝ) ^ (j + 1) / 2 = 2 ^ j by rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)],
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, div_le_div_iff₀ hs h2, one_mul]
  apply (mul_le_mul_iff_left₀ hj).mp
  conv_lhs at hm =>
    rhs
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
  rwa [mul_assoc, mul_comm ((2 : ℝ) ^ M)]

/-- Dyadic scale selection in `eq:fixed-scale`. The input `m n` is the
exponent of the maximizing scale B. The subsequence hypothesis is the
profile conclusion at t = 4, y = 0. -/
theorem fixed_dyadic_scale (s : ℕ → ℝ → ℝ) (m : ℕ → ℕ) {M lam : ℝ}
    (hM : 3 < M) (hlam : lam < 1) (hs : ∀ n, 0 < s n (2 ^ m n))
    (hmax : ∀ n j, s n (2 ^ j) / ((2 : ℝ) ^ j) ^ M ≤
      s n (2 ^ m n) / ((2 : ℝ) ^ m n) ^ M)
    (hextract : ∀ p : ℕ → ℕ, StrictMono p → ∃ v : ℕ → ℕ, StrictMono v ∧
      Tendsto (fun n => s (p (v n)) (2 ^ m (p (v n)) / 2) / s (p (v n)) (2 ^ m (p (v n))))
        atTop (𝓝 ((4 : ℝ) ^ (-1 / 2 - lam)))) :
    ∀ᶠ n in atTop, (2 : ℝ) ^ m n = 1 := by
  by_contra hn
  obtain ⟨p, hp, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨v, _, hv⟩ := hextract p hp
  have hle : (4 : ℝ) ^ (-1 / 2 - lam) ≤ (2 : ℝ) ^ (-M) := by
    refine le_of_tendsto hv (Filter.Eventually.of_forall fun n => ?_)
    let i := p (v n)
    have hne : m i ≠ 0 := fun he => hbad (v n) (by change (2 : ℝ) ^ m i = 1; rw [he, pow_zero])
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hsi := hs i
    have hmi := hmax i j
    change s i (2 ^ m i / 2) / s i (2 ^ m i) ≤ _
    rw [hj] at hsi hmi ⊢
    exact previous_scale_bound hsi hmi
  have he : (4 : ℝ) ^ (-1 / 2 - lam) = (2 : ℝ) ^ ((2 : ℝ) * (-1 / 2 - lam)) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [he] at hle
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by linarith : -M < 2 * (-1 / 2 - lam))).not_ge hle

end Dyadic

section Modes

private lemma constant_integrating_factor {a : ℝ → ℝ} {p : ℝ}
    (hode : ∀ t : ℝ, 0 < t → HasDerivAt a (-(p * a t) / t) t)
    {t : ℝ} (ht : 0 < t) : t ^ p * a t = a 1 := by
  let g := fun x : ℝ => x ^ p * a x
  have hder (x : ℝ) (hx : 0 < x) : HasDerivAt g 0 x := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).fun_mul (hode x hx)
    rw [Real.rpow_sub_one hx.ne'] at h
    convert h using 1
    ring
  have hc : g t = g 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hder x hx).deriv) ht zero_lt_one
  exact hc.trans (by simp [g])

/-- Coefficient equation used in `eq:profile` with p = 1/2 + λⱼ.
This identifies the full time dependence of each spectral projection. -/
theorem profile_coefficient {a : ℝ → ℝ} {p : ℝ}
    (hode : ∀ t : ℝ, 0 < t → HasDerivAt a (-(p * a t) / t) t)
    {t : ℝ} (ht : 0 < t) : a t = a 1 * t ^ (-p) := by
  rw [← constant_integrating_factor hode ht, Real.rpow_neg ht.le, mul_comm (t ^ p), mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht p).ne', mul_one]

/-- Elimination of the higher modes in `eq:profile`. If a coefficient
cannot grow faster than t^(-M/2), its constant is zero for p > M/2. -/
theorem higher_coefficient_zero {a : ℝ → ℝ} {p M C : ℝ}
    (hode : ∀ t : ℝ, 0 < t → HasDerivAt a (-(p * a t) / t) t) (hp : M / 2 < p)
    (hbound : ∀ t ∈ Ioc (0 : ℝ) 1, |a t| ≤ C * t ^ (-(M / 2))) :
    ∀ t : ℝ, 0 < t → a t = 0 := by
  have he : 0 < p - M / 2 := sub_pos.mpr hp
  have hlim : Tendsto (fun t : ℝ => C * t ^ (p - M / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => C * t ^ (p - M / 2)) :=
      (Real.continuous_rpow_const he.le).const_mul C
    simpa only [Real.zero_rpow he.ne', mul_zero] using
      (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hz : |a 1| ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t ht ht1
    have ht0 : 0 < t := ht
    rw [← constant_integrating_factor hode ht0, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg ht0.le p), sub_eq_add_neg, Real.rpow_add ht0]
    exact (mul_le_mul_of_nonneg_left (hbound t ⟨ht0, ht1.le⟩)
      (Real.rpow_nonneg ht0.le p)).trans_eq (mul_left_comm _ _ _)
  intro t ht
  rw [profile_coefficient hode ht, abs_nonpos_iff.mp hz, zero_mul]

end Modes

section Gaussian

/-- The one-frequency integrand in `eq:gaussian-transform`. -/
noncomputable def gaussianMode (τ u t y : ℝ) : ℝ :=
  Real.exp (-(τ * t * u ^ 2) / 2) * Real.cos (Real.sqrt (τ * t) * y * u)

private lemma mode_y (τ u t y : ℝ) :
    HasDerivAt (gaussianMode τ u t)
      (Real.exp (-(τ * t * u ^ 2) / 2) *
        (-Real.sin (Real.sqrt (τ * t) * y * u) * (Real.sqrt (τ * t) * u))) y := by
  have h := ((((hasDerivAt_id' y).const_mul (Real.sqrt (τ * t))).mul_const u).cos).const_mul
    (Real.exp (-(τ * t * u ^ 2) / 2))
  rw [mul_one] at h
  exact h

private lemma mode_yy {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (u y : ℝ) :
    HasDerivAt (deriv (gaussianMode τ u t)) (-(τ * t * u ^ 2) * gaussianMode τ u t y) y := by
  have h := (((((hasDerivAt_id' y).const_mul (Real.sqrt (τ * t))).mul_const u).sin.fun_neg).mul_const
    (Real.sqrt (τ * t) * u)).const_mul (Real.exp (-(τ * t * u ^ 2) / 2))
  have hf : deriv (gaussianMode τ u t) = fun z => Real.exp (-(τ * t * u ^ 2) / 2) *
      (-Real.sin (Real.sqrt (τ * t) * z * u) * (Real.sqrt (τ * t) * u)) :=
    funext fun z => (mode_y τ u t z).deriv
  rw [hf]
  convert h using 1
  unfold gaussianMode
  have hs := Real.sq_sqrt (mul_pos hτ ht).le
  ring_nf
  rw [hs]
  ring

private lemma mode_t {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (u y : ℝ) :
    HasDerivAt (fun v => gaussianMode τ u v y)
      ((-(τ * t * u ^ 2) * gaussianMode τ u t y + y * deriv (gaussianMode τ u t) y) / (2 * t)) t := by
  have hz := (hasDerivAt_id' t).const_mul τ
  have he := ((hz.mul_const (u ^ 2)).fun_neg.div_const 2).exp
  have hc := (((hz.sqrt (mul_pos hτ ht).ne').mul_const y).mul_const u).cos
  have hs := Real.sq_sqrt (mul_pos hτ ht).le
  have hp := Real.sqrt_pos_of_pos (mul_pos hτ ht)
  rw [(mode_y τ u t y).deriv]
  unfold gaussianMode
  convert he.fun_mul hc using 1
  field_simp
  ring_nf
  rw [hs]
  ring

variable {I : Type*} [Fintype I]

/-- A finite Gaussian cosine transform as in `sec:angles`. The scaled
weights w absorb the normalizing factor 1/h, with u = b/B. -/
noncomputable def gaussianAverage (τ : ℝ) (w u : I → ℝ) (t y : ℝ) : ℝ :=
  ∑ i, w i * gaussianMode τ (u i) t y

private lemma average_y (τ : ℝ) (w u : I → ℝ) (t : ℝ) :
    deriv (gaussianAverage τ w u t) = fun y =>
      ∑ i, w i * deriv (gaussianMode τ (u i) t) y := by
  funext y
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (mode_y τ (u i) t y).differentiableAt.hasDerivAt.const_mul (w i)).deriv

private lemma average_yy {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (w u : I → ℝ) (y : ℝ) :
    deriv (deriv (gaussianAverage τ w u t)) y =
      ∑ i, w i * (-(τ * t * u i ^ 2) * gaussianMode τ (u i) t y) := by
  rw [average_y]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (mode_yy hτ ht (u i) y).const_mul (w i)).deriv

/-- The PDE in `eq:gaussian-transform` for the finite-prior transforms,
before passing to the locally uniform limit. -/
theorem gaussian_average_pde {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (w u : I → ℝ) (y : ℝ) :
    t * deriv (fun v => gaussianAverage τ w u v y) t =
      (deriv (deriv (gaussianAverage τ w u t)) y +
        y * deriv (gaussianAverage τ w u t) y) / 2 := by
  have htime : deriv (fun v => gaussianAverage τ w u v y) t =
      ∑ i, w i * ((-(τ * t * u i ^ 2) * gaussianMode τ (u i) t y +
        y * deriv (gaussianMode τ (u i) t) y) / (2 * t)) :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (mode_t hτ ht (u i) y).const_mul (w i)).deriv
  rw [htime, average_yy hτ ht, average_y, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Passage to the limit in `eq:gaussian-transform` once convergence of
the three partial derivatives is available. The number of support points
may vary with the prior. -/
theorem gaussian_limit_pde {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (w u : ∀ n, J n → ℝ)
    (V : ℝ → ℝ → ℝ) (y : ℝ)
    (htime : Tendsto (fun n => deriv (fun v => gaussianAverage τ (w n) (u n) v y) t)
      atTop (𝓝 (deriv (fun v => V v y) t)))
    (hspace : Tendsto (fun n => deriv (gaussianAverage τ (w n) (u n) t) y)
      atTop (𝓝 (deriv (V t) y)))
    (hsecond : Tendsto (fun n => deriv (deriv (gaussianAverage τ (w n) (u n) t)) y)
      atTop (𝓝 (deriv (deriv (V t)) y))) :
    t * deriv (fun v => V v y) t =
      (deriv (deriv (V t)) y + y * deriv (V t) y) / 2 := by
  have hl := (tendsto_const_nhds (x := t)).mul htime
  have hr := (hsecond.add ((tendsto_const_nhds (x := y)).mul hspace)).div_const 2
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall fun n =>
    gaussian_average_pde hτ ht (w n) (u n) y)) hr

end Gaussian

/-- The boundary conclusion in `eq:gaussian-transform`. Here D is the
normalized boundary comparison and W is the finite cosine transform.
The identification of their difference on the short interval is an input. -/
theorem gaussian_limit_boundary {τ r C : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (D : ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (han : AnalyticOnNhd ℝ (fun t => V t C) (Ioi 0))
    (heven : ∀ t, 0 < t → V t (-C) = V t C)
    (hD : ∀ t ∈ Ioo 0 r, Tendsto (fun n => D n t) atTop (𝓝 0))
    (hW : ∀ t ∈ Ioo 0 r, Tendsto (fun n => W n t C) atTop (𝓝 (V t C)))
    (hcomp : ∀ t ∈ Ioo 0 r, Tendsto (fun n => D n t - 2 * τ * W n t C) atTop (𝓝 0)) :
    ∀ t > 0, V t C = 0 ∧ V t (-C) = 0 := by
  have hlocal (t : ℝ) (ht : t ∈ Ioo 0 r) : V t C = 0 := by
    have h := tendsto_nhds_unique ((hD t ht).sub ((hW t ht).const_mul (2 * τ))) (hcomp t ht)
    exact (mul_eq_zero.mp (sub_eq_zero.mp h).symm).resolve_left (by positivity)
  have hmid : 0 < r / 2 := half_pos hr
  have hnear : (fun t => V t C) =ᶠ[𝓝 (r / 2)] (0 : ℝ → ℝ) := by
    filter_upwards [Ioo_mem_nhds hmid (half_lt_self hr)] with t ht using hlocal t ht
  have hg := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hmid hnear
  intro t ht
  exact ⟨hg ht, (heven t ht).trans (hg ht)⟩

section Angular

open MeasureTheory

/-- Twice the t-derivative of the angular quotient after integration
over a Gaussian in `sec:angles`, preceding `eq:inverse`. -/
noncomputable def angularDerivative (C t v : ℝ) : ℝ :=
  let D := 1 - t * v
  D ^ (-3 / 2 : ℝ) * Real.exp (-(C ^ 2 * t * v * (1 - v)) / (2 * D)) *
    (1 - C ^ 2 * (1 - v) / D)

private lemma angular_bound_lower (C : ℝ) {t v L : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hL : 0 < L) (hLD : L ≤ 1 - t * v) :
    ‖angularDerivative C t v‖ ≤ L ^ (-3 / 2 : ℝ) * (1 + C ^ 2) := by
  let D := 1 - t * v
  have hv' := sub_nonneg.mpr hv.2
  have hd : 1 - v ≤ D := sub_le_sub_left (mul_le_of_le_one_left hv.1 ht.2) 1
  have hp : 0 < D := hL.trans_le hLD
  have he : Real.exp (-(C ^ 2 * t * v * (1 - v)) / (2 * D)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1) hv.1) hv')) (by positivity)
  have hl : 0 ≤ C ^ 2 * (1 - v) / D := by positivity
  have hu : C ^ 2 * (1 - v) / D ≤ C ^ 2 :=
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  have hb : |1 - C ^ 2 * (1 - v) / D| ≤ 1 + C ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg C]
  have hr := Real.rpow_le_rpow_of_nonpos hL hLD (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  unfold angularDerivative
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) he).trans hr)
    hb (abs_nonneg _) (Real.rpow_nonneg hL.le _)

private lemma angular_bound (C : ℝ) {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) :
    ‖angularDerivative C t v‖ ≤ (1 - v) ^ (-3 / 2 : ℝ) * (1 + C ^ 2) := by
  exact angular_bound_lower C ht ⟨hv.1, hv.2.le⟩ (sub_pos.mpr hv.2)
    (sub_le_sub_left (mul_le_of_le_one_left hv.1 ht.2) 1)

private lemma angular_negative {C v : ℝ} (hC : 1 < C) (hv : v < 1) :
    angularDerivative C 1 v < 0 := by
  have hp := sub_pos.mpr hv
  unfold angularDerivative
  dsimp only
  rw [one_mul, mul_div_cancel_right₀ _ hp.ne']
  exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    (by nlinarith)

private lemma angular_measurable (C t : ℝ) : Measurable (angularDerivative C t) := by
  unfold angularDerivative
  fun_prop

private lemma angular_continuous (C : ℝ) {v : ℝ} (hv : v < 1) :
    ContinuousAt (fun t => angularDerivative C t v) 1 := by
  have hp : 1 - 1 * v ≠ 0 := by linarith
  have hq : 2 * (1 - 1 * v) ≠ 0 := mul_ne_zero (by norm_num) hp
  unfold angularDerivative
  fun_prop (disch := first | exact hp | exact hq | left; exact hp)

/-- The divergence argument behind `eq:inverse`. The differentiated
angular identity on the open unit interval rules out both having no atom
at one and having an integrable inverse moment. The atom case is explicit
because real powers at zero in Lean are finite. -/
theorem angular_inverse_obstruction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 1 < C) (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ v, angularDerivative C t v ∂μ) = 0) :
    ¬ ((∀ᵐ v ∂μ, v ≠ 1) ∧ Integrable (fun v : ℝ => (1 - v) ^ (-3 / 2 : ℝ)) μ) := by
  rintro ⟨hne, hi⟩
  have hv : ∀ᵐ v ∂μ, v ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [hs, hne] with v hv hne using ⟨hv.1, lt_of_le_of_ne hv.2 hne⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht hp
    exact ⟨hp, ht⟩
  have hm := hi.mul_const (1 + C ^ 2)
  have hlim : Tendsto (fun t => ∫ v, angularDerivative C t v ∂μ) (𝓝[<] 1)
      (𝓝 (∫ v, angularDerivative C 1 v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun t => (angular_measurable C t).aestronglyMeasurable)
      ?_ hm ?_
    · filter_upwards [ht] with t ht
      filter_upwards [hv] with v hv using angular_bound C (Ioo_subset_Icc_self ht) hv
    · filter_upwards [hv] with v hv using
        tendsto_nhdsWithin_of_tendsto_nhds (angular_continuous C hv.2).tendsto
  have hz : (∫ v, angularDerivative C 1 v ∂μ) = 0 :=
    tendsto_nhds_unique (hlim.congr' (ht.mono fun t h => hzero t h)) tendsto_const_nhds
  have hi1 : Integrable (angularDerivative C 1) μ :=
    hm.mono' (angular_measurable C 1).aestronglyMeasurable
      (hv.mono fun _ h => angular_bound C ⟨zero_le_one, le_rfl⟩ h)
  have hneg : ∀ᵐ v ∂μ, angularDerivative C 1 v < 0 :=
    hv.mono fun _ h => angular_negative hC h.2
  have hnon : 0 ≤ᵐ[μ] -angularDerivative C 1 := hneg.mono fun _ h => neg_nonneg.mpr h.le
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnon hi1.neg).mp (by
    simp only [Pi.neg_apply, integral_neg, hz, neg_zero])
  obtain ⟨v, hn, he⟩ := (hneg.and heq).exists
  exact hn.ne (neg_eq_zero.mp he)

end Angular

section AveragedIdentity

open MeasureTheory

/-- The Gaussian average in `sec:angles`, with its removable value at v = 0. -/
noncomputable def angularQuotient (C t v : ℝ) : ℝ :=
  let D := 1 - t * v
  if v = 0 then (1 - C ^ 2) * t / 2 else
    (D ^ (-1 / 2 : ℝ) * Real.exp (-(C ^ 2 * t * v * (1 - v)) / (2 * D)) - 1) / v

private lemma angular_diff (C : ℝ) {t v : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => angularQuotient C s v) (angularDerivative C t v / 2) t := by
  by_cases hz : v = 0
  · subst v
    simpa [angularQuotient, angularDerivative] using
      (((hasDerivAt_id' t).const_mul (1 - C ^ 2)).div_const 2)
  have hd : 0 < 1 - t * v :=
    sub_pos.mpr ((mul_le_of_le_one_right ht.1 hv.2).trans_lt ht.2)
  have hD := ((hasDerivAt_id' t).mul_const v).const_sub 1
  have hnum := ((((hasDerivAt_id' t).const_mul (C ^ 2)).mul_const v).mul_const (1 - v)).fun_neg
  have hE := (hnum.div (hD.const_mul 2) (mul_ne_zero (by norm_num) hd.ne')).exp
  have hpow := hD.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hd.ne')
  have h := (((hpow.fun_mul hE).sub_const 1).div_const v)
  simp only [Pi.div_apply] at h
  simp only [angularQuotient, hz, ite_false]
  convert h using 1
  unfold angularDerivative
  dsimp only
  rw [show (-3 / 2 : ℝ) = (-1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub_one hd.ne']
  field_simp
  ring

private lemma angular_ld_bound (C : ℝ) {t r v : ℝ} (hr : r < 1)
    (ht : t ∈ Icc (0 : ℝ) r) (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖angularDerivative C t v / 2‖ ≤ (1 - r) ^ (-3 / 2 : ℝ) * (1 + C ^ 2) := by
  have htv := (mul_le_of_le_one_right ht.1 hv.2).trans ht.2
  rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans
    (angular_bound_lower C ⟨ht.1, ht.2.trans hr.le⟩ hv (sub_pos.mpr hr) (sub_le_sub_left htv 1))

private lemma quotient_meas (C t : ℝ) : Measurable (angularQuotient C t) := by
  unfold angularQuotient
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const (by fun_prop)

private lemma quotient_integrable (C : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (angularQuotient C t) μ := by
  refine Integrable.of_bound (quotient_meas C t).aestronglyMeasurable
    ((1 - t) ^ (-3 / 2 : ℝ) * (1 + C ^ 2)) ?_
  filter_upwards [hs] with v hv
  have hdiff (x : ℝ) (hx : x ∈ Icc 0 t) :=
    angular_diff C (t := x) ⟨hx.1, hx.2.trans_lt ht.2⟩ hv
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun z => angularQuotient C z v)
    (fun z => angularDerivative C z v / 2) ht.1
    (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
    (fun z hz => hdiff z (Ioo_subset_Icc_self hz))
  have hz : angularQuotient C 0 v = 0 := by simp [angularQuotient]
  rw [hz, sub_zero, sub_zero] at he
  have hb := angular_ld_bound C ht.2 (Ioo_subset_Icc_self hx) hv
  rw [← (eq_div_iff ht.1.ne').mp he, norm_mul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht.2.le).trans hb

/-- Differentiate the Gaussian-averaged identity under the angular integral
as in `sec:angles`. The compact-subinterval bound includes both endpoints
of the angular support. -/
theorem differentiate_angular_identity (C : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ v, angularQuotient C t v ∂μ) = 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (∫ v, angularDerivative C t v ∂μ) = 0 := by
  obtain ⟨r, htr, hr⟩ := exists_between ht.2
  let L := (1 - r) ^ (-3 / 2 : ℝ) * (1 + C ^ 2)
  have hg := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := angularQuotient C) (F' := fun x v => angularDerivative C x v / 2)
    (Ioo_mem_nhds ht.1 htr)
    (Filter.Eventually.of_forall fun x => (quotient_meas C x).aestronglyMeasurable)
    (quotient_integrable C μ hs ht)
    ((angular_measurable C t).div_const 2).aestronglyMeasurable
    (hs.mono fun v hv x hx => angular_ld_bound C hr (Ioo_subset_Icc_self hx) hv)
    (integrable_const L)
    (hs.mono fun v hv x hx => angular_diff C ⟨hx.1.le, hx.2.trans hr⟩ hv)
  have he : (fun x => ∫ v, angularQuotient C x v ∂μ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using hzero x hx
  have hz := hg.2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
  rw [integral_div] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (by norm_num)

/-- The inverse moment of `eq:inverse` cannot be finite under the averaged
identity in `sec:angles`. The Gaussian averaging step is an input. -/
theorem inverse_moment_of_averaged_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 1 < C) (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ v, angularQuotient C t v ∂μ) = 0) :
    ¬ ((∀ᵐ v ∂μ, v ≠ 1) ∧ Integrable (fun v : ℝ => (1 - v) ^ (-3 / 2 : ℝ)) μ) :=
  angular_inverse_obstruction μ hC hs (differentiate_angular_identity C μ hs hzero)

end AveragedIdentity

section GaussianAveraging

open MeasureTheory ProbabilityTheory
open scoped NNReal

private noncomputable def gauWeight (t x : ℝ) := Real.exp (-(x ^ 2) / (2 * t))

private noncomputable def gauMass (t : ℝ) := Real.sqrt (2 * Real.pi * t)

private lemma gau_mass_pos {t : ℝ} (ht : 0 < t) : 0 < gauMass t := by
  unfold gauMass
  positivity

private lemma weight_eq_gaussian {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ x, gauWeight t x * f x) = gauMass t * ∫ x, f x ∂gaussianReal 0 ⟨t, ht.le⟩ := by
  have hn : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 :=
    fun he => ht.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) he)
  rw [integral_gaussianReal_eq_integral_smul hn, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
  change gauWeight t x * f x = gauMass t * ((gauMass t)⁻¹ * gauWeight t x * f x)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (gau_mass_pos ht).ne', one_mul]

private lemma gaussian_cos (v : ℝ≥0) (r : ℝ) :
    (∫ x, Real.cos (r * x) ∂gaussianReal 0 v) = Real.exp (-(v : ℝ) * r ^ 2 / 2) := by
  let f (x : ℝ) := Complex.exp ((r : ℂ) * x * Complex.I)
  have hi : Integrable f (gaussianReal 0 v) := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 (Filter.Eventually.of_forall ?_)
    intro x
    unfold f
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hf (x : ℝ) : Real.cos (r * x) = RCLike.re (f x) := by
    change Real.cos (r * x) = (f x).re
    unfold f
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hf]
  rw [integral_re hi]
  change (∫ x, Complex.exp ((r : ℂ) * x * Complex.I) ∂gaussianReal 0 v).re = _
  rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_sub, ← neg_div, ← neg_mul]
  have he : -(v : ℂ) * r ^ 2 / 2 = ((-(v : ℝ) * r ^ 2 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma weight_integrable {t : ℝ} (ht : 0 < t) : Integrable (gauWeight t) := by
  have he : gauWeight t = fun x : ℝ => Real.exp (-(1 / (2 * t)) * x ^ 2) := by
    funext x
    unfold gauWeight
    congr 1
    ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by positivity)

private lemma second_moment {t : ℝ} (ht : 0 < t) :
    (∫ x, gauWeight t x * x ^ 2) = gauMass t * t := by
  have h (v : ℝ≥0) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = v := by
    have he := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at he
    simpa only [sub_zero] using he
  exact (weight_eq_gaussian ht (fun x => x ^ 2)).trans
    (congrArg (gauMass t * ·) (h ⟨t, ht.le⟩))

private lemma weighted_cos {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (∫ x, gauWeight t x * Real.cos (r * x)) =
      gauMass t * Real.exp (-t * r ^ 2 / 2) :=
  (weight_eq_gaussian ht (fun x => Real.cos (r * x))).trans
    (congrArg (gauMass t * ·) (gaussian_cos ⟨t, ht.le⟩ r))

private lemma weight_integral {t : ℝ} (ht : 0 < t) : (∫ x, gauWeight t x) = gauMass t := by
  simpa using weighted_cos ht 0

/-- The quotient in `eq:angulartransform`, including its value at zero. -/
noncomputable def angularIntegrand (C x v : ℝ) : ℝ :=
  if v = 0 then (1 - C ^ 2) * x ^ 2 / 2 else
    (Real.exp (v * x ^ 2 / 2) * Real.cos (C * Real.sqrt (v * (1 - v)) * x) - 1) / v

private lemma tilted_weight {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    gauWeight t x * Real.exp (v * x ^ 2 / 2) = gauWeight (t / (1 - t * v)) x := by
  have hd : 0 < 1 - t * v := sub_pos.mpr ((mul_le_of_le_one_right ht.1.le hv.2).trans_lt ht.2)
  unfold gauWeight
  rw [← Real.exp_add]
  congr 1
  have htp := ht.1
  field_simp
  ring

private lemma tilted_mass {t D : ℝ} (ht : 0 < t) (hD : 0 < D) :
    gauMass (t / D) = gauMass t * D ^ (-1 / 2 : ℝ) := by
  unfold gauMass
  rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hD.le, div_eq_mul_inv]

private lemma angular_gaussian_integral (C : ℝ) {t v : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ x, gauWeight t x * angularIntegrand C x v) = gauMass t * angularQuotient C t v := by
  by_cases hz : v = 0
  · subst v
    have he (x : ℝ) : gauWeight t x * angularIntegrand C x 0 =
        ((1 - C ^ 2) / 2) * (gauWeight t x * x ^ 2) := by
      simp only [angularIntegrand, ite_true]
      ring
    simp_rw [he]
    rw [integral_const_mul, second_moment ht.1]
    simp [angularQuotient]
    ring
  let r := C * Real.sqrt (v * (1 - v))
  have hd : 0 < 1 - t * v := sub_pos.mpr ((mul_le_of_le_one_right ht.1.le hv.2).trans_lt ht.2)
  have hp := div_pos ht.1 hd
  have hc : Integrable (fun x => gauWeight (t / (1 - t * v)) x * Real.cos (r * x)) :=
    (weight_integrable hp).mul_bdd (by fun_prop) (c := 1)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he (x : ℝ) : gauWeight t x * angularIntegrand C x v =
      (gauWeight (t / (1 - t * v)) x * Real.cos (r * x) - gauWeight t x) / v := by
    simp only [angularIntegrand, hz, ite_false]
    rw [← mul_div_assoc, mul_sub, mul_one, ← mul_assoc,
      tilted_weight ht hv]
  simp_rw [he]
  rw [integral_div, integral_sub hc (weight_integrable ht.1), weighted_cos hp,
    weight_integral ht.1, tilted_mass ht.1 hd]
  have he' : -(t / (1 - t * v)) * r ^ 2 / 2 =
      -(C ^ 2 * t * v * (1 - v)) / (2 * (1 - t * v)) := by
    rw [show r ^ 2 = C ^ 2 * (v * (1 - v)) from by
      unfold r
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))]]
    field_simp
  rw [he']
  simp only [angularQuotient, hz, ite_false]
  ring

private lemma angular_numerator_bound {y z : ℝ} (hy : 0 ≤ y) :
    |Real.exp y * Real.cos z - 1| ≤ (y + z ^ 2 / 2) * Real.exp y := by
  have hpos := Real.exp_pos y
  have hlo : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr hy
  have hup : (-y + 1) * Real.exp y ≤ 1 := by
    convert mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) hpos.le using 1
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := z)) hpos.le
  have hu := mul_le_mul_of_nonneg_left (Real.cos_le_one z) hpos.le
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sq_nonneg z) hpos.le, mul_nonneg hy hpos.le]

private lemma angular_integrand_bound (C x : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖angularIntegrand C x v‖ ≤ (1 + C ^ 2) / 2 * x ^ 2 * Real.exp (x ^ 2 / 2) := by
  have hu := Real.one_le_exp_iff.mpr (show 0 ≤ x ^ 2 / 2 by positivity)
  rw [Real.norm_eq_abs]
  by_cases hz : v = 0
  · simp only [angularIntegrand, hz, ite_true, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num :
      (0 : ℝ) < 2), sq_abs]
    have hc : |1 - C ^ 2| ≤ 1 + C ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg C]
    exact (show |1 - C ^ 2| * x ^ 2 / 2 ≤ (1 + C ^ 2) / 2 * x ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x)]).trans
        (le_mul_of_one_le_right (by positivity) hu)
  have hp := lt_of_le_of_ne hv.1 (Ne.symm hz)
  have hn := angular_numerator_bound (z := C * Real.sqrt (v * (1 - v)) * x)
    (show 0 ≤ v * x ^ 2 / 2 by positivity)
  simp only [angularIntegrand, hz, ite_false, abs_div, abs_of_pos hp]
  refine (div_le_iff₀ hp).mpr (hn.trans ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))]
  have hx : v * x ^ 2 / 2 ≤ x ^ 2 / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hv.2) (by norm_num)
  rw [mul_right_comm _ (Real.exp _)]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (by positivity)
  nlinarith [mul_nonneg (sq_nonneg C) (mul_nonneg (sq_nonneg v) (sq_nonneg x))]

private lemma angular_product_integrable (C : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (Function.uncurry fun v x => gauWeight t x * angularIntegrand C x v)
      (μ.prod volume) := by
  have hp : 0 < (1 - t) / (2 * t) := div_pos (sub_pos.mpr ht.2) (mul_pos two_pos ht.1)
  have hi : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-((1 - t) / (2 * t)) * x ^ 2)) := by
    simpa only [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hp
      (by norm_num : (-1 : ℝ) < 2)
  refine ((hi.const_mul ((1 + C ^ 2) / 2)).comp_snd μ).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry gauWeight angularIntegrand
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.exp (-(p.2 ^ 2) / (2 * t)))).mul
      (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (by fun_prop) (by fun_prop))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs] with p hp
    rcases p with ⟨v, x⟩
    dsimp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ gauWeight t x from (Real.exp_pos _).le)]
    refine (mul_le_mul_of_nonneg_left (angular_integrand_bound C x hp) (Real.exp_pos _).le).trans_eq ?_
    have he : gauWeight t x * Real.exp (x ^ 2 / 2) =
        Real.exp (-((1 - t) / (2 * t)) * x ^ 2) := by
      unfold gauWeight
      rw [← Real.exp_add]
      congr 1
      have htp := ht.1
      field_simp
      ring
    rw [← he]
    unfold gauWeight
    ring

/-- Gaussian averaging of `eq:angulartransform`. Fubini follows from
an integrable Gaussian majorant uniform over v, including v = 0. -/
theorem average_angular_transform (C : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x, (∫ v, angularIntegrand C x v ∂μ) = 0)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (∫ v, angularQuotient C t v ∂μ) = 0 := by
  have h := angular_product_integrable C μ hs ht
  have he : gauMass t * (∫ v, angularQuotient C t v ∂μ) = 0 := by
    calc
      _ = ∫ v, gauMass t * angularQuotient C t v ∂μ := (integral_const_mul _ _).symm
      _ = ∫ v, ∫ x, gauWeight t x * angularIntegrand C x v ∂volume ∂μ :=
        integral_congr_ae (hs.mono fun _ hv => (angular_gaussian_integral C ht hv).symm)
      _ = ∫ x, ∫ v, gauWeight t x * angularIntegrand C x v ∂μ ∂volume :=
        integral_integral_swap h
      _ = 0 := by simp_rw [integral_const_mul, hzero, mul_zero, integral_zero]
  exact (mul_eq_zero.mp he).resolve_left (gau_mass_pos ht.1).ne'

/-- From `eq:angulartransform` to the angular inverse moment in
`eq:inverse`. The conclusion allows either an atom at one or failure
of integrability of (1−v)^(-3/2). -/
theorem angular_transform_forces_inverse_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 1 < C) (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x, (∫ v, angularIntegrand C x v ∂μ) = 0) :
    ¬ ((∀ᵐ v ∂μ, v ≠ 1) ∧ Integrable (fun v : ℝ => (1 - v) ^ (-3 / 2 : ℝ)) μ) :=
  inverse_moment_of_averaged_identity μ hC hs (average_angular_transform C μ hs hzero)

end GaussianAveraging

section Tail

open MeasureTheory

private lemma power_ratio {q M : ℝ} (hq : 0 < q) (n : ℕ) :
    (q ^ n) ^ M * (q ^ (n + 1)) ^ (-3 / 2 : ℝ) =
      q ^ (-3 / 2 : ℝ) * (q ^ (M - 3 / 2)) ^ n := by
  rw [pow_succ, Real.mul_rpow (by positivity) hq.le, ← mul_assoc,
    ← Real.rpow_add (pow_pos hq n) M, ← Real.rpow_natCast_mul hq.le,
    ← Real.rpow_mul_natCast hq.le, mul_comm (n : ℝ),
    show M + (-3 / 2 : ℝ) = M - 3 / 2 by ring, mul_comm]

private lemma tail_no_atom (μ : Measure ℝ) [IsFiniteMeasure μ] {K M : ℝ} (hM : 0 < M)
    (htail : ∀ s > 0, μ.real {v | 1 - v ≤ s} ≤ K * s ^ M) :
    ∀ᵐ v ∂μ, v ≠ 1 := by
  have hlim : Tendsto (fun s : ℝ => K * s ^ M) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => K * s ^ M) := (Real.continuous_rpow_const hM.le).const_mul K
    simpa only [Real.zero_rpow hM.ne', mul_zero] using
      (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto hlim ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (measureReal_mono ?_).trans (htail s hs)
  intro v hv
  have he : v = 1 := not_not.mp hv
  exact show 1 - v ≤ s from by rw [he, sub_self]; exact le_of_lt hs

private lemma tail_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {K M : ℝ} (hM : 3 / 2 < M)
    (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (htail : ∀ s > 0, μ.real {v | 1 - v ≤ s} ≤ K * s ^ M) :
    Integrable (fun v : ℝ => (1 - v) ^ (-3 / 2 : ℝ)) μ := by
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let f (v : ℝ) := (1 - v) ^ (-3 / 2 : ℝ)
  let S (n : ℕ) := {v : ℝ | 1 - v ∈ Ioc (q ^ (n + 1)) (q ^ n)}
  have hmeas (n : ℕ) : MeasurableSet (S n) :=
    (measurable_const.sub measurable_id) measurableSet_Ioc
  have hb (n : ℕ) (v : ℝ) (hv : v ∈ S n) :
      ‖f v‖ ≤ (q ^ (n + 1)) ^ (-3 / 2 : ℝ) := by
    have hp := pow_pos hq (n + 1)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp.trans hv.1).le _)]
    exact Real.rpow_le_rpow_of_nonpos hp hv.1.le (by norm_num)
  have hi (n : ℕ) : IntegrableOn f (S n) μ :=
    IntegrableOn.of_bound (measure_lt_top μ _)
      ((measurable_const.sub measurable_id).pow measurable_const).aestronglyMeasurable _
      ((ae_restrict_iff' (hmeas n)).mpr (Filter.Eventually.of_forall (hb n)))
  have hgeo := Real.rpow_lt_one hq.le hq' (sub_pos.mpr hM)
  have hsum := (summable_geometric_of_lt_one (Real.rpow_nonneg hq.le _) hgeo).mul_left
    (K * q ^ (-3 / 2 : ℝ))
  have hsets : IntegrableOn f (⋃ n, S n) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm hi
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_ hsum
    intro n
    have hm : μ.real (S n) ≤ K * (q ^ n) ^ M :=
      (measureReal_mono (show S n ⊆ {v | 1 - v ≤ q ^ n} from fun _ hv => hv.2)).trans (htail _ (pow_pos hq n))
    refine (setIntegral_mono_on (hi n).norm (integrable_const _) (hmeas n) (hb n)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (pow_pos hq _).le _)).trans_eq ?_
    rw [mul_assoc, power_ratio hq, ← mul_assoc]
  have hne := tail_no_atom μ (by linarith : 0 < M) htail
  rw [← integrableOn_univ]
  refine hsets.mono_set_ae ?_
  filter_upwards [hs, hne] with v hv hn
  intro _
  obtain ⟨n, hn⟩ := exists_nat_pow_near_of_lt_one (sub_pos.mpr (lt_of_le_of_ne hv.2 hn))
    (sub_le_self 1 hv.1) hq hq'
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- The lower-tail contradiction used to infer B = o(A) in
`sec:angles`. The tilt is expressed by measure domination. For the
limiting law of Y = τ⁻¹√(1−v), no bound of order s^M with M > 3
can hold for all positive s. -/
theorem angular_tail_obstruction (η ν : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ν] {C L τ M K : ℝ} (hC : 1 < C) (hτ : 0 < τ) (hM : 3 < M)
    (hs : ∀ᵐ v ∂η, v ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x, (∫ v, angularIntegrand C x v ∂η) = 0)
    (hL : 0 ≤ L) (hdom : ∀ S : Set ℝ, MeasurableSet S → η.real S ≤ L * ν.real S) :
    ¬ ∀ s > 0, ν.real {v : ℝ | τ⁻¹ * Real.sqrt (1 - v) < s} ≤ K * s ^ M := by
  intro ht
  have htail (s : ℝ) (hp : 0 < s) :
      η.real {v : ℝ | 1 - v ≤ s} ≤
        (L * K * (2 * τ⁻¹) ^ M) * s ^ (M / 2) := by
    have hr := Real.sqrt_pos_of_pos hp
    have hsub : {v : ℝ | 1 - v ≤ s} ⊆
        {v : ℝ | τ⁻¹ * Real.sqrt (1 - v) < 2 * τ⁻¹ * Real.sqrt s} := by
      intro v hv
      have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (inv_pos.mpr hτ).le
      exact hle.trans_lt (by nlinarith [mul_pos (inv_pos.mpr hτ) hr])
    refine (hdom _ (measurableSet_le (measurable_const.sub measurable_id) measurable_const)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((measureReal_mono hsub).trans (ht _ (by positivity))) hL).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hr.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (1 / 2 : ℝ) * M = M / 2 by ring]
    ring
  exact (angular_transform_forces_inverse_moment η hC hs hzero)
    ⟨tail_no_atom η (by linarith : 0 < M / 2) htail,
      tail_integrable η (by linarith : 3 / 2 < M / 2) hs htail⟩

end Tail

end CLRT
