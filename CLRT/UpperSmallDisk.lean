module

public import CLRT.InterpolationDisk
public import CLRT.PoleCalibrationTaylor

/-!
# Repeated disk interpolation and the quadratic factor

In `sec:logproof`, the unnormalized gain bound can lose an arbitrarily
small amount in its exponent. Iterating the real-to-complex estimate on
successively smaller fixed disks makes this loss as small as desired.
The Taylor remainders at opposite shifts cancel the linear term.
-/

@[expose] public section
noncomputable section

open Metric Set Filter Topology
namespace CLRT.Upper

private theorem interpolation_powers (K D : ℝ) (j : ℕ) :
    (K * Real.exp (-D))^5 * (K * Real.exp (-(1-(4/9)^j) * D))^4 =
      (K * Real.exp (-(1-(4/9)^(j+1)) * D))^9 := by
  rw [mul_pow,mul_pow,mul_pow,← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_natCast_mul,
    mul_mul_mul_comm,← Real.exp_add]
  push_cast
  rw [show (5:ℝ)* -D + 4 * (-(1-(4/9)^j)*D) = 9 * (-(1-(4/9)^(j+1))*D) by
    rw [pow_succ]; ring]
  ring

private theorem repeated_disk (j : ℕ) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ {K D : ℝ}, 0 < K → 0 ≤ D → ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ K) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ K * Real.exp (-D)) →
      ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ K * Real.exp (-(1-(4/9)^j) * D) := by
  induction j with
  | zero =>
    refine ⟨1,⟨zero_lt_one,le_rfl⟩,?_⟩
    intro K D _ _ f _ hb _ z hz
    simpa using hb z hz
  | succ j ih =>
    obtain ⟨r,⟨hr,hr'⟩,hh⟩ := ih
    refine ⟨r/200,⟨by positivity,by linarith⟩,?_⟩
    intro K D hK hD f hf hb hs z hz
    have hm : K * Real.exp (-D) ≤ K * Real.exp (-(1-(4/9)^j) * D) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ (4/9:ℝ)^j * D by positivity])
    have hb' := hh hK hD f hf hb hs
    have hr'' : 200 * (r/200) = r := by ring
    have h := disk_interp (η := r/200) (by positivity) (by positivity) hm f hf.differentiableOn
      (fun t ht => hs t ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (fun w hw => hb' w (by rwa [hr''] at hw)) z
      (by simpa only [mem_closedBall,dist_zero_right] using hz)
    rw [interpolation_powers] at h
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h

/-- `sec:logproof`. For any loss in the exponent, the smaller disk is
fixed independently of the radius, test, and mean direction. -/
theorem disk_rate {c d : ℝ} (hc : 0 < c) (hd : d < c) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ {K R : ℝ}, 0 < K → ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ K) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ K * Real.exp (-c * R^2)) →
      ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ K * Real.exp (-d * R^2) := by
  have h : Tendsto (fun j : ℕ => (1-(4/9)^j)*c) atTop (𝓝 c) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 4/9) (by norm_num)
    simpa using (ht.const_sub 1).mul_const c
  obtain ⟨j,hj⟩ := (h.eventually (eventually_gt_nhds hd)).exists
  obtain ⟨r,hr,hb⟩ := repeated_disk j
  refine ⟨r,hr,?_⟩
  intro K R hK f hf hu hs z hz
  simp only [neg_mul] at hs
  refine (hb (D := c*R^2) hK (by positivity) f hf hu hs z hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)

/-- `sec:logproof`. The first derivatives in the two Taylor expansions
cancel. Nonnegative gain for the opposite shift then gives an upper
bound for either individual gain. -/
theorem quadratic_bound {f : ℂ → ℂ} {g : ℝ → ℝ} {r K a : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ f) (hz : f 0 = 0)
    (he : ∀ t : ℝ, f t = ↑(g t)) (hn : ∀ t, 0 ≤ g t)
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ K) (ha : |a| ≤ r) :
    g a ≤ (8*K/r^2) * a^2 := by
  have ht (t : ℝ) (h : |t| = |a|) :
      ‖(g t : ℂ) - (t:ℂ)*deriv f 0‖ ≤ 4*K/r^2 * a^2 := by
    have hh := (Scale.pole_taylor hr hf.differentiableOn hb).2 (t:ℂ)
      (by simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,h] using ha)
    simpa only [hz,sub_zero,he,Complex.norm_real,Real.norm_eq_abs,h,sq_abs] using hh
  have h := (norm_add_le _ _).trans (add_le_add (ht a rfl) (ht (-a) (abs_neg a)))
  rw [Complex.ofReal_neg,neg_mul,sub_neg_eq_add,sub_add_add_cancel,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hn a) (hn (-a)))] at h
  refine (le_add_of_nonneg_right (hn (-a))).trans (h.trans_eq ?_)
  ring

end CLRT.Upper
