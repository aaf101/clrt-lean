module

public import CLRT.GaussianLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace CLRT.GaussianLimit
open Set Filter Metric
open scoped Topology

/-- `eq:scale-growth` for the normalized weights and rescaled supports of D.3. -/
def ScaleGrowth (K M : ℝ) (s : ℕ → Finset ℕ) (w u : ℕ → ℕ → ℝ) : Prop :=
  ∀ n, ∀ x : ℝ, 0 ≤ x → (∑ i ∈ s n with u n i ≤ x, w n i) ≤ K * (1 + x) ^ M

private lemma norm_cos (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  unfold Complex.cos
  rw [norm_div, Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, mul_two]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  all_goals exact (Complex.re_le_norm _).trans (by simp)

private def shell (x : ℝ) : ℕ := ⌊x⌋₊ + 2

private lemma envelope {a : ℝ} (ha : 0 < a) (L x : ℝ) (hx : 0 ≤ x) :
    -a * x ^ 2 / 2 + L * x ≤ (L + 1) ^ 2 / (2 * a) + 2 - shell x := by
  have hj : (shell x : ℝ) ≤ x + 2 := by simpa [shell] using Nat.floor_le hx
  have h : -a * x ^ 2 / 2 + (L + 1) * x ≤ (L + 1) ^ 2 / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a*x - (L+1))]
  linarith

private def envelopeConst (τ : ℝ) (z : ℂ × ℂ) :=
  (‖Complex.sqrt (τ * z.1) * z.2‖ + 1)^2 / (2 * (τ * z.1.re)) + 2

private lemma envelopeContinuous {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (envelopeConst τ) domain := by
  have ht : ContinuousOn (fun z : ℂ × ℂ => (τ : ℂ) * z.1) domain :=
    (continuous_const.mul continuous_fst).continuousOn
  have hr := Complex.differentiableOn_sqrt.continuousOn.comp ht (by
    intro z hz
    have htz := mul_pos hτ (show 0 < z.1.re from hz)
    exact Complex.mem_slitPlane_iff.mpr (.inl (by simpa using htz)))
  exact ((((hr.mul continuous_snd.continuousOn).norm.add continuousOn_const).pow 2).div
    (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp continuous_fst))).continuousOn
    (fun _ hz => (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hτ hz)).ne')).add
    continuousOn_const

private lemma termBound {τ w x C : ℝ} {z : ℂ × ℂ} (hτ : 0 < τ) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hz : z ∈ domain) (hC : envelopeConst τ z ≤ C) :
    ‖(w : ℂ) * Complex.exp (-(τ * z.1) * (x : ℂ)^2 / 2) *
      Complex.cos (Complex.sqrt (τ * z.1) * z.2 * (x : ℂ))‖ ≤
      w * Real.exp (C - shell x) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, Complex.norm_exp, mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (norm_cos _) (Real.exp_pos _).le).trans ?_) hw
  rw [← Real.exp_add, Real.exp_le_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx,
    ← Complex.ofReal_pow, Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re]
  simp only [Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, Complex.mul_re, zero_mul]
  exact (envelope (mul_pos hτ hz) _ _ hx).trans (sub_le_sub hC le_rfl)

variable {K M τ : ℝ} {s : ℕ → Finset ℕ} {w u : ℕ → ℕ → ℝ}

private lemma shellMass (hK : 0 ≤ K) (hg : ScaleGrowth K M s w u)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (n j : ℕ) (hj : j ∈ (s n).image (fun i => shell (u n i))) :
    (∑ i ∈ s n with shell (u n i) = j, w n i) ≤ K * (j : ℝ)^⌈M⌉₊ := by
  have h1 : 1 ≤ (j : ℝ) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [shell, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) ⌊u n i⌋₊]
  have hs : (s n).filter (fun i => shell (u n i) = j) ⊆
      (s n).filter (fun i => u n i ≤ (j : ℝ) - 1) := by
    intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    rw [← he, shell, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one (u n i)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i hi _ => hw n i (Finset.mem_filter.mp hi).1)).trans ?_
  refine (hg n _ (sub_nonneg.mpr h1)).trans ?_
  rw [add_sub_cancel, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil M)) hK

private def majorant (K M C : ℝ) (j : ℕ) :=
  K * (j : ℝ)^⌈M⌉₊ * Real.exp (C - j)

private lemma majorant_summable (K M C : ℝ) : Summable (majorant K M C) := by
  apply ((Real.summable_pow_mul_exp_neg_nat_mul ⌈M⌉₊ zero_lt_one).mul_left
    (K * Real.exp C)).congr
  intro j
  simp only [majorant, sub_eq_add_neg, Real.exp_add, neg_one_mul]
  ring

private lemma shellSum (hK : 0 ≤ K) (hg : ScaleGrowth K M s w u)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (n : ℕ) (C : ℝ) :
    (∑ i ∈ s n, w n i * Real.exp (C - shell (u n i))) ≤ ∑' j, majorant K M C j := by
  let g := fun i => shell (u n i)
  let t := (s n).image g
  have hm : ∀ i ∈ s n, g i ∈ t := fun i hi => Finset.mem_image_of_mem g hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ ((majorant_summable K M C).sum_le_tsum t
    (fun _ _ => by unfold majorant; positivity))
  refine Finset.sum_le_sum (fun j hj => ?_)
  unfold majorant
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shellMass hK hg hw n j hj) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply le_of_eq
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [show shell (u n i) = j from (Finset.mem_filter.mp hi).2]

/-- Appendix D.3. The mass bound in `eq:scale-growth` implies uniform boundedness
on every compact subset of the right half-plane times the complex plane.
The exponent `M` is allowed to be real. -/
theorem compactBounds_of_scaleGrowth (hτ : 0 < τ) (hK : 0 ≤ K)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (hu : ∀ n, ∀ i ∈ s n, 0 ≤ u n i)
    (hg : ScaleGrowth K M s w u) :
    CompactBounds (fun n => average τ (s n) (w n) (u n)) domain := by
  intro S hs hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ((envelopeContinuous hτ).mono hs)
  refine ⟨∑' j, majorant K M C j, ?_⟩
  intro n z hz
  unfold average
  refine (norm_sum_le _ _).trans (le_trans ?_ (shellSum hK hg hw n C))
  exact Finset.sum_le_sum (fun i hi => termBound hτ (hw n i hi) (hu n i hi) (hs hz)
    ((le_abs_self _).trans (hC z hz)))

private lemma scale_shrink (hK : 0 ≤ K) (hM : 0 ≤ M) (hg : ScaleGrowth K M s w u)
    {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) :
    ScaleGrowth (K * b⁻¹ ^ M) M s w (fun n i => b * u n i) := by
  intro n x hx
  simp only [mul_comm b, ← le_div_iff₀ hb]
  refine (hg n _ (div_nonneg hx hb.le)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hb.le) (by positivity : 0 ≤ 1 + x)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hM) hK
  rw [mul_add, mul_one, div_eq_inv_mul]
  exact add_le_add (one_le_inv₀ hb |>.mpr h1) le_rfl

open scoped ComplexOrder in
private lemma termReal {τ w x t : ℝ} (y : ℝ) (hτ : 0 < τ) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (ht : 0 < t) :
    ‖(w : ℂ) * Complex.exp (-(τ * (t : ℂ)) * (x : ℂ)^2 / 2) *
      Complex.cos (Complex.sqrt (τ * (t : ℂ)) * (y : ℂ) * (x : ℂ))‖ ≤
      w * Real.exp (1 / (2*τ) + 2 - shell (Real.sqrt t * x)) := by
  have hcos : ‖Complex.cos (Complex.sqrt (τ * (t : ℂ)) * (y : ℂ) * (x : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, Complex.sqrt_of_nonneg (by exact_mod_cast (mul_pos hτ ht).le),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, Complex.norm_exp]
  refine (mul_le_of_le_one_right (by positivity) hcos).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hw
  rw [← Complex.ofReal_pow, Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re]
  simp only [Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, Complex.mul_re]
  have he := envelope hτ 0 (Real.sqrt t * x) (by positivity)
  rw [mul_pow, Real.sq_sqrt ht.le] at he
  linarith

private lemma majorant_scale {t : ℝ} (ht : 0 < t) (K M C : ℝ) :
    (∑' j, majorant (K * (Real.sqrt t)⁻¹ ^ M) M C j) =
      (∑' j, majorant K M C j) * t ^ (-(M/2)) := by
  have he : (Real.sqrt t)⁻¹ ^ M = t ^ (-(M/2)) := by
    rw [Real.inv_rpow (Real.sqrt_nonneg t), Real.sqrt_eq_rpow, Real.rpow_neg ht.le,
      ← Real.rpow_mul ht.le, show (1:ℝ)/2 * M = M/2 by ring]
  rw [he, ← tsum_mul_right]
  apply tsum_congr
  intro j
  unfold majorant
  ring

/-- Appendix D.3. The growth bound in `eq:scale-growth` also controls the
averages uniformly in real `y` as `t` decreases to zero, preserving the real
exponent `M/2`. -/
theorem small_time_bound (hτ : 0 < τ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (hu : ∀ n, ∀ i ∈ s n, 0 ≤ u n i)
    (hg : ScaleGrowth K M s w u) :
    ∃ C : ℝ, ∀ n, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ,
      ‖average τ (s n) (w n) (u n) (t, y)‖ ≤ C * t ^ (-(M/2)) := by
  let B := 1 / (2*τ) + 2
  refine ⟨∑' j, majorant K M B j, ?_⟩
  intro n t ht y
  rw [← majorant_scale ht.1]
  have hr := scale_shrink hK hM hg (Real.sqrt_pos.mpr ht.1) (Real.sqrt_le_one.mpr ht.2)
  unfold average
  refine (norm_sum_le _ _).trans (le_trans ?_ (shellSum (by positivity) hr hw n B))
  exact Finset.sum_le_sum (fun i hi => termReal y hτ (hw n i hi) (hu n i hi) ht.1)

private lemma average_normalization (τ : ℝ) (s : Finset ℕ) (w u : ℕ → ℝ)
    (h : (∑ i ∈ s, w i * Real.exp (-τ * (u i)^2 / 2)) = 1) :
    average τ s w u (1, 0) = 1 := by
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  simpa only [average, mul_one, mul_zero, zero_mul, Complex.cos_zero] using hc

/-- Appendix D.3. From `eq:scale-growth` and the normalization of the finite
weights, extract a single limit as in `eq:gaussian-transform` with the required
growth near the time origin. -/
theorem gaussian_limit_of_scaleGrowth (hτ : 0 < τ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (hu : ∀ n, ∀ i ∈ s n, 0 ≤ u n i)
    (hg : ScaleGrowth K M s w u)
    (hn : ∀ n, (∑ i ∈ s n, w n i * Real.exp (-τ * (u n i)^2 / 2)) = 1) :
    ∃ (p : ℕ → ℕ) (f : ℂ × ℂ → ℂ), StrictMono p ∧ DifferentiableOn ℂ f domain ∧
      f (1, 0) = 1 ∧ (∀ t : ℂ, 0 < t.re → ∀ y, f (t, -y) = f (t, y)) ∧
      (∀ vs : List (ℂ × ℂ), TendstoLocallyUniformlyOn
        (fun n => partials vs (average τ (s (p n)) (w (p n)) (u (p n))))
        (partials vs f) atTop domain) ∧
      ∃ C : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖f (t, y)‖ ≤ C * t ^ (-(M/2)) := by
  obtain ⟨p, f, hp, hd, hf, he, hv⟩ := gaussian_subsequence hτ s w u
    (compactBounds_of_scaleGrowth hτ hK hw hu hg) (fun n => average_normalization _ _ _ _ (hn n))
  obtain ⟨C, hC⟩ := small_time_bound hτ hK hM hw hu hg
  refine ⟨p, f, hp, hd, hf, he, hv, C, ?_⟩
  intro t ht y
  have hl := ((hv []).tendsto_at (show ((t, y) : ℂ × ℂ) ∈ domain from ht.1)).norm
  exact le_of_tendsto hl (Eventually.of_forall (fun n => hC (p n) t ht y))

end CLRT.GaussianLimit
