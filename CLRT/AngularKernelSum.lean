module

public import CLRT.AngularKernelTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric Topology

namespace CLRT.Scale
open Nuisance

variable {k : ℕ}

private theorem enlarged_mass (i : Fin k) (μ : FinitePrior Alt) {A τ M : ℝ} {m : ℕ}
    (hm : Best i μ A τ M m) (j : ℕ) :
    mass i μ A τ (2^m * 2^j) ≤ mass i μ A τ (2^m) * ((2:ℝ)^j)^M := by
  have h := (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^(m+j))^M)).mp (hm (m+j))
  rw [pow_add, Real.mul_rpow (by positivity) (by positivity)] at h
  exact h.trans_eq (by field_simp)

private theorem softened {τ t D u L : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (hD : 0 < D) (hd : 32 ≤ t*D^2) (hL : L ≤ u^2) :
    Real.exp (-τ*t*u^2/32) ≤ Real.exp (-τ*t*L/64) * Real.exp (-τ*(u/D)^2/2) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ : 32*(u/D)^2 ≤ t*u^2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg u)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hτ.le, mul_le_mul_of_nonneg_left hL (mul_pos hτ ht).le]

private def target (τ t c u : ℝ) : ℂ :=
  ↑(2*τ*Real.exp (-τ*t*u^2/2)*Real.cos (Real.sqrt (t*c)*u))

private def sample (i : Fin k) (A B t c : ℝ) (x : Alt) :=
  J i A ↑(t/B^2) c ↑(Real.sqrt (t*c)/B) x

private theorem target_norm {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (c u : ℝ) :
    ‖target τ t c u‖ ≤ 2*τ*Real.exp (-τ*t*u^2/32) := by
  rw [target, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
    0 < 2*τ*Real.exp (-τ*t*u^2/2))]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg (mul_pos hτ ht).le (sq_nonneg u)])

private theorem target_le {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) (c u : ℝ) :
    ‖target τ t c u‖ ≤ 2*τ := by
  refine (target_norm hτ ht c u).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr ?_))
  linarith only [mul_nonneg (mul_pos hτ ht).le (sq_nonneg u)]

variable {A c : ℕ → ℝ} {τ t c₀ : ℝ} {μ : ℕ → FinitePrior Alt} {m : ℕ → ℕ} {M : ℝ}

private theorem near_error (i : Fin k) (hτ : 0 < τ) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hc₀ : 0 < c₀) (hA : Tendsto A atTop atTop)
    (hAB : Tendsto (fun n => A n/(2:ℝ)^m n) atTop atTop) (hc : Tendsto c atTop (𝓝 c₀))
    {D ε : ℝ} (hD : 0 < D) (hd : 32 ≤ t*D^2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x : Alt, |radius x/A n - 1/τ| < δ →
      ‖sample i (A n) (2^m n) t (c n) x - target τ t c₀ (x.b/2^m n)‖ ≤
        ε * Real.exp (-τ*(x.b/(2^m n*D))^2/2) := by
  have htp := ht.1
  have hh := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop
      (by positivity : 0 < τ*t/64))).const_mul (66*τ))
  rw [mul_zero] at hh
  obtain ⟨L,hL,hL'⟩ := ((hh.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop (64*(c₀+1)*(2/τ)^2/t))).exists
  have hs : 66*τ * Real.exp (-τ*t*L/64) ≤ ε := by
    rw [show -τ*t*L/64 = -(τ*t/64*L) by ring]
    exact hL.le
  have hB : ∀ n, (1:ℝ) ≤ 2^m n := fun _ => one_le_pow₀ (by norm_num)
  obtain ⟨δ,hδ,hu⟩ := J_gaussian_uniform i hτ ⟨ht.1,ht.2.le⟩ hA hB hAB hc (Real.sqrt L)
    (by positivity : 0 < ε * Real.exp (-τ*(Real.sqrt L/D)^2/2))
  refine ⟨min δ (1/(2*τ)), by positivity, ?_⟩
  filter_upwards [hA.eventually (J_gaussian_tail i hτ), hu, hc.eventually (lt_mem_nhds hc₀),
    hc.eventually (gt_mem_nhds (lt_add_one c₀)),
    ((hA.atTop_mul_atTop₀ hA).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (eventually_ge_atTop (c₀+1))] with n hj hn hcp hcs hsize
  intro x hx
  rw [lt_min_iff, abs_lt] at hx
  have hh' := abs_lt.mp hx.2
  let u := x.b / 2^m n
  rw [← div_div x.b]
  by_cases hs' : u ≤ Real.sqrt L
  · refine (hn x hs' (abs_lt.mpr hx.1)).le.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hε.le)
    have h₁ := pow_le_pow_left₀ (div_nonneg (div_nonneg x.hb (by positivity)) hD.le)
      (div_le_div_of_nonneg_right hs' hD.le) 2
    linarith only [mul_le_mul_of_nonneg_left h₁ hτ.le]
  have hlu := (Real.sqrt_le_iff.mp (le_of_not_ge hs')).2
  have hρ : radius x / A n ∈ Icc (1/(2*τ)) (2/τ) := by
    constructor <;> linarith [show 1/τ = 2*(1/(2*τ)) by field_simp, show 2/τ = 2*(1/τ) by ring]
  have h₁ := hj _ t (c n) x (hB n) ⟨ht.1,ht.2.le⟩ hcp.le
    (hcs.le.trans (by rwa [sq])) hρ (by
      linarith only [mul_le_mul_of_nonneg_right hcs.le (sq_nonneg (2/τ)),
        (div_le_iff₀ htp).mp hL', mul_le_mul_of_nonneg_left hlu htp.le])
  refine (norm_sub_le _ _).trans ((add_le_add h₁ (target_norm hτ htp c₀ u)).trans ?_)
  change 64*τ*Real.exp (-τ*t*u^2/32)+2*τ*Real.exp (-τ*t*u^2/32) ≤ _
  rw [← add_mul,show 64*τ+2*τ = 66*τ by ring]
  exact (mul_le_mul_of_nonneg_left (softened hτ htp hD hd hlu) (by positivity : 0 ≤ 66*τ)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

private theorem far_error (i : Fin k) (hτ : 0 < τ) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hc₀ : 0 < c₀) (hA : Tendsto A atTop atTop) (hc : Tendsto c atTop (𝓝 c₀))
    (hN : ∀ᶠ n in atTop, Z τ (μ n) * Real.exp ((A n)^2 / (2*τ)) / (A n)^(k+4) ≤
      N i (A n) (μ n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (B : ℝ), 1 ≤ B → ∀ S : Finset (μ n).indices,
      (∀ x ∈ S, δ ≤ |radius x / A n - 1/τ|) →
      (∑ x ∈ S, derivativeWeight i (A n) (μ n) x *
        ‖sample i (A n) B t (c n) x - target τ t c₀ (x.val.b/B)‖) ≤
      (1+2*τ)*Real.exp (-(τ*δ^2/8)*(A n)^2) := by
  filter_upwards [hA.eventually (J_tail i hτ hδ (c₀+2)),hN,
    hA.eventually (concentration i hτ hδ),hc.eventually (lt_mem_nhds hc₀),
    hc.eventually (gt_mem_nhds (lt_add_one c₀)), hA.eventually (eventually_gt_atTop 0)]
    with n hj hn hp hcp hcs ha
  intro B hB S hS
  have hb := zero_lt_one.trans_le hB
  have ht' := ht.1
  have hw := div_le_self ht'.le (one_le_pow₀ hB (n := 2))
  have hw' : 0 ≤ t/B^2 := by positivity
  have h₁ : ‖1-(↑(t/B^2):ℂ)‖ ≤ 1+margin τ δ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [margin_pos hτ hδ]
  have h₂ := hj _ (c n) (Real.sqrt (t*c n)/B : ℝ) h₁
    (by rw [Complex.norm_real,Real.norm_of_nonneg hw']; linarith [ht.2])
    (by rw [Complex.norm_real,Real.norm_of_nonneg hcp.le]; linarith)
    (by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (Real.sqrt_nonneg _) hB).trans ((Real.sqrt_le_iff).mpr
        ⟨by positivity, by nlinarith [ht.2]⟩)) (μ n) hn S hS
  have h₃ := (hp _ hn S hS).trans (Real.exp_le_exp.mpr
    (show -(τ*δ^2/4)*(A n)^2 ≤ -(τ*δ^2/8)*(A n)^2 by
      linarith only [show 0 ≤ τ*δ^2*(A n)^2 by positivity]))
  refine (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl (target_le hτ ht' c₀ _)))
    (derivativeWeight_nonneg i ha (μ n) x))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [add_mul, one_mul, mul_comm (2*τ)]
  exact add_le_add h₂ (mul_le_mul_of_nonneg_right h₃ (by positivity))

open scoped ComplexOrder in
private theorem sum_bound (i : Fin k) (μ : FinitePrior Alt) {A : ℝ} (B c : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (ht : 0 < t) (hc₀ : 0 < c₀) :
    ‖Tavg i A μ ↑(t/B^2) c ↑(Real.sqrt (t*c)/B) / ↑(mass i μ A τ B) -
      2*(τ:ℂ)*transform i μ A τ B (t, Real.sqrt (c₀/τ))‖ ≤
      (∑ x : μ.indices, derivativeWeight i A μ x *
        ‖sample i A B t c x - target τ t c₀ (x.val.b/B)‖) / mass i μ A τ B := by
  have he : Real.sqrt (τ*t)*Real.sqrt (c₀/τ) = Real.sqrt (t*c₀) := by
    rw [← Real.sqrt_mul (mul_pos hτ ht).le, show τ*t*(c₀/τ) = t*c₀ by field_simp]
  have hp := mass_pos i μ hA τ B
  rw [Tavg, transform, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← Complex.ofReal_mul τ t, Complex.sqrt_of_nonneg (by exact_mod_cast (mul_pos hτ ht).le),
    Complex.ofReal_re, ← Complex.ofReal_mul (Real.sqrt (τ*t)), he]
  have hn := derivativeWeight_nonneg i hA μ x
  have hh := norm_mul ((derivativeWeight i A μ x / mass i μ A τ B : ℝ):ℂ)
    (sample i A B t c x - target τ t c₀ (x.val.b/B))
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hn hp.le), div_mul_eq_mul_div] at hh
  rw [← hh]
  apply le_of_eq
  congr 1
  unfold target sample
  push_cast
  ring_nf

private theorem exp_mass (i : Fin k) (hτ : 0 < τ) (hM : 0 < M)
    (hA : Tendsto A atTop atTop) (hm : ∀ n, Best i (μ n) (A n) τ M (m n))
    (hN : ∀ᶠ n in atTop, Z τ (μ n) * Real.exp ((A n)^2 / (2*τ)) / (A n)^(k+4) ≤
      N i (A n) (μ n)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1+2*τ)*Real.exp (-(τ*δ^2/8)*(A n)^2) /
      mass i (μ n) (A n) τ (2^m n) < ε := by
  let L := 2 * Nuisance.K τ M * (2/τ)^M
  have hL : 0 ≤ L := by have := Nuisance.K_pos τ M; unfold L; positivity
  let b := τ*δ^2/8
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [inverse_mass i hτ hM hA hm hN,hA.eventually (eventually_ge_atTop 1),
    ((tendsto_exp_mul_div_rpow_atTop M b hb).comp hA).eventually
      (eventually_gt_atTop ((1+2*τ)*L/ε))] with n hn ha he
  have hap := zero_lt_one.trans_le ha
  have hs := hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (div_le_self hap.le (one_le_pow₀ (by norm_num))) hM.le) hL)
  rw [div_eq_mul_inv, neg_mul, Real.exp_neg]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_lt_iff₀ (Real.exp_pos _)]
  have h₂ := (div_lt_div_iff₀ hε (Real.rpow_pos_of_pos hap M)).mp he
  have h₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show A n ≤ (A n)^2 by nlinarith) hb.le)
  exact (by rw [← mul_assoc]; exact h₂.trans_le (by rw [mul_comm ε]; gcongr))

/-- The approximation in `eq:gaussian-transform` summed with the actual
normalized derivative weights. A single larger dyadic scale absorbs the
Gaussian envelope, using exactly the maximizing property from D.2. -/
theorem gaussian_average (i : Fin k) (hτ : 0 < τ) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hc₀ : 0 < c₀) (hM : 0 < M) (hA : Tendsto A atTop atTop)
    (hm : ∀ n, Best i (μ n) (A n) τ M (m n))
    (hB : Tendsto (fun n => (2:ℝ)^m n / A n) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 c₀))
    (hN : ∀ᶠ n in atTop, Z τ (μ n) * Real.exp ((A n)^2 / (2*τ)) / (A n)^(k+4) ≤
      N i (A n) (μ n)) :
    Tendsto (fun n => let B : ℝ := 2^m n
      Tavg i (A n) (μ n) ↑(t/B^2) (c n) ↑(Real.sqrt (t*c n)/B) /
        ↑(mass i (μ n) (A n) τ B) -
        2*(τ:ℂ)*transform i (μ n) (A n) τ B (t, Real.sqrt (c₀/τ))) atTop (𝓝 0) := by
  have hAB : Tendsto (fun n => A n/(2:ℝ)^m n) atTop atTop := by
    have hb' := (tendsto_nhdsWithin_iff.mpr ⟨hB,
      (hA.eventually (eventually_gt_atTop 0)).mono (fun n hn =>
        show (2:ℝ)^m n/A n ∈ Ioi (0:ℝ) from div_pos (by positivity) hn)⟩).inv_tendsto_nhdsGT_zero
    exact hb'.congr (fun n => by simp)
  have hd := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨j,hj⟩ := (((hd.atTop_mul_atTop₀ hd).const_mul_atTop ht.1).eventually
    (eventually_ge_atTop 32)).exists
  let D := (2:ℝ)^j
  have hD : 0 < D := by unfold D; positivity
  have hd' : 32 ≤ t*D^2 := by rwa [sq]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  let η := (ε/2)/D^M
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hu⟩ := near_error i hτ ht hc₀ hA hAB hc hD hd' hη
  filter_upwards [hu,far_error i hτ ht hc₀ hA hc hN hδ,
    exp_mass i hτ hM hA hm hN hδ (half_pos hε),hA.eventually (eventually_gt_atTop 0)]
    with n hn hf he ha
  let B : ℝ := 2^m n
  let P := fun x : (μ n).indices => δ ≤ |radius x / A n - 1/τ|
  let p := derivativeWeight i (A n) (μ n)
  let e := fun x : (μ n).indices =>
    ‖sample i (A n) B t (c n) x - target τ t c₀ (x.val.b/B)‖
  have hp := derivativeWeight_nonneg i ha (μ n)
  have hpos := mass_pos i (μ n) ha τ B
  have hh : (∑ x with ¬P x, p x * e x) ≤ η * mass i (μ n) (A n) τ (B*D) := by
    unfold mass
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun x _ _ => mul_nonneg hη.le (mul_nonneg (hp x) (Real.exp_pos _).le)))
    intro x hx
    rw [mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (hn x (lt_of_not_ge (Finset.mem_filter.mp hx).2)) (hp x)
  refine (sum_bound i (μ n) B (c n) ha hτ ht.1 hc₀).trans_lt ?_
  change (∑ x, p x * e x) / mass i (μ n) (A n) τ B < ε
  rw [← Finset.sum_filter_add_sum_filter_not _ P,add_div]
  have hfar := (div_le_div_of_nonneg_right
    (hf B (one_le_pow₀ (by norm_num)) (Finset.univ.filter P) (fun x hx => (Finset.mem_filter.mp hx).2))
    hpos.le).trans_lt he
  have hnear := div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
    (enlarged_mass i (μ n) (hm n) j) hη.le)) hpos.le
  refine (add_lt_add_of_lt_of_le hfar hnear).trans_eq ?_
  change ε/2 + (ε/2 / D^M)*(mass i (μ n) (A n) τ B * D^M) / mass i (μ n) (A n) τ B = ε
  field_simp
  ring

end CLRT.Scale
