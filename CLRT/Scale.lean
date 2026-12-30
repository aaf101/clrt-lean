module

public import CLRT.DualSequence
public import CLRT.RadialBound
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
open Filter Set Topology
namespace CLRT.Scale

def radius (x : Alt) := Real.sqrt (x.a ^ 2 + x.b ^ 2)
def tilt (τ : ℝ) (x : Alt) := Real.exp (τ * (x.a ^ 2 + x.b ^ 2) / 2)
def Z (τ : ℝ) (μ : FinitePrior Alt) := tiltNormalizer (tilt τ) μ

theorem Z_pos (τ : ℝ) (μ : FinitePrior Alt) : 0 < Z τ μ := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne (μ.nonneg i) hn.symm) (Real.exp_pos _)⟩

def tilted (τ : ℝ) (μ : FinitePrior Alt) (i : μ.indices) :=
  μ.weight i * tilt τ i / Z τ μ

theorem tilted_total (τ : ℝ) (μ : FinitePrior Alt) : ∑ i, tilted τ μ i = 1 := by
  simp only [tilted, ← Finset.sum_div]
  exact div_self (Z_pos τ μ).ne'

def shell (μ : FinitePrior Alt) (n : ℕ) : Finset μ.indices :=
  Finset.univ.filter fun i => ⌊radius i⌋₊ = n

/-- `sec:escape`. Under the tilted probabilities, the mass above every
fixed integer radius converges to one. -/
def Escapes (τ : ℝ) (μ : ℕ → FinitePrior Alt) : Prop :=
  ∀ L : ℕ, Tendsto (fun j => ∑ i : (μ j).indices with L ≤ ⌊radius i.val⌋₊, tilted τ (μ j) i)
    atTop (𝓝 1)

private theorem many_shells (L : ℕ) :
    ∃ M : ℕ, L ≤ M ∧ ∀ t : Finset ℕ, (∀ n ∈ t, M ≤ n) →
      ∑ n ∈ t, 1 / (n : ℝ) ^ 2 < 1/2 := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hs (Iio (1/2)) (Iio_mem_nhds (by norm_num))
  refine ⟨L + s.sup id + 1, by omega, fun t ht => hs t ?_⟩
  apply Finset.disjoint_left.mpr
  intro n htn hsn
  have h : n ≤ s.sup id := Finset.le_sup (f := id) hsn
  exact (by omega : ¬ L + s.sup id + 1 ≤ n) (ht n htn)

private theorem eventual_shell {τ : ℝ} {μ : ℕ → FinitePrior Alt}
    (he : Escapes τ μ) (L : ℕ) :
    ∀ᶠ j in atTop, ∃ n : ℕ, L ≤ n ∧
      1 / (n : ℝ) ^ 2 < ∑ i ∈ shell (μ j) n, tilted τ (μ j) i := by
  obtain ⟨M, hM, hsum⟩ := many_shells L
  filter_upwards [(he M).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with j hj
  let r (i : (μ j).indices) := ⌊radius i⌋₊
  let s := Finset.univ.filter fun i => M ≤ r i
  let t := s.image r
  have hmt (n : ℕ) (hn : n ∈ t) : M ≤ n := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hi).2
  have hh : ∑ n ∈ t, 1 / (n : ℝ)^2 < ∑ i ∈ s, tilted τ (μ j) i :=
    (hsum t hmt).trans hj
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := t)
    (fun i hi => Finset.mem_image_of_mem r hi)] at hh
  obtain ⟨n, hn, hlt⟩ := Finset.exists_lt_of_sum_lt hh
  refine ⟨n, hM.trans (hmt n hn), hlt.trans_le ?_⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ _
    exact div_nonneg (mul_nonneg ((μ j).nonneg i) (Real.exp_pos _).le) (Z_pos _ _).le

/-- `eq:scale`. After passing to a subsequence we can choose integers
n → ∞ with mass at least n⁻² in [n, n+1) under the actual tilted priors. -/
theorem select_shells {τ : ℝ} {μ : ℕ → FinitePrior Alt} (he : Escapes τ μ) :
    ∃ j n : ℕ → ℕ, StrictMono j ∧ Tendsto n atTop atTop ∧
      ∀ l, 0 < n l ∧ 1 / (n l : ℝ) ^ 2 <
        ∑ i ∈ shell (μ (j l)) (n l), tilted τ (μ (j l)) i := by
  obtain ⟨j, hj, hm⟩ := extraction_forall_of_eventually (fun l => eventual_shell he (l+1))
  choose n hn using hm
  exact ⟨j, n, hj, tendsto_atTop_mono (fun l => Nat.le_of_lt (hn l).1) tendsto_id,
    fun l => ⟨Nat.zero_lt_of_lt (hn l).1, (hn l).2⟩⟩

/-- The average derivative N(A) in `sec:escape`. -/
def N {k : ℕ} (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) :=
  ∑ x : μ.indices, μ.weight x * deriv (sphereF i) ((A * radius x) ^ 2)

theorem radius_pos (x : Alt) : 0 < radius x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos x.ha) (sq_nonneg _))

private theorem shell_exp {τ : ℝ} (hτ : 0 < τ) (μ : FinitePrior Alt)
    (n : ℕ) (x : μ.indices) (hx : x ∈ shell μ n) :
    tilt τ x * Real.exp ((τ * n)^2 / (2 * τ)) ≤
      Real.exp (τ/2) * Real.exp (τ * n * radius x) := by
  have he := (Finset.mem_filter.mp hx).2
  have h₁ := Nat.floor_le (radius_pos x).le
  have h₂ := Nat.lt_floor_add_one (radius x)
  rw [he] at h₁ h₂
  have hs : (radius x - n)^2 ≤ 1 := by nlinarith
  have hsq : radius x ^ 2 = x.val.a ^ 2 + x.val.b ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [tilt, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hsq]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hτ.le]

private theorem sphere_deriv_bound {k : ℕ} {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C)
    (i : Fin k) (h : ∀ t : ℝ, 1 ≤ t → C * Real.exp t ≤
      t ^ (((k : ℝ) + 1)/2) * deriv (sphereF i) (t^2)) (μ : FinitePrior Alt)
    (n : ℕ) (hn : 0 < n) (hA : 1 ≤ τ*n) (x : μ.indices) (hx : x ∈ shell μ n) :
    C * tilt τ x * Real.exp ((τ * n)^2 / (2 * τ)) ≤
      (Real.exp (τ/2) * (2/τ) ^ (((k : ℝ) + 1)/2)) * (τ * n)^(k+1) *
        deriv (sphereF i) ((τ * n * radius x)^2) := by
  let p := ((k : ℝ) + 1)/2
  let A : ℝ := τ*n
  have he := (Finset.mem_filter.mp hx).2
  have h₁ := Nat.floor_le (radius_pos x).le
  have h₂ := Nat.lt_floor_add_one (radius x)
  rw [he] at h₁ h₂
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 ≤ radius x := hn'.trans h₁
  have ht : 1 ≤ A * radius x := one_le_mul_of_one_le_of_one_le hA hR
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hu : A * radius x ≤ 2 / τ * A ^ 2 := by
    calc
      _ ≤ A * (2*n) := mul_le_mul_of_nonneg_left (by linarith) hAp.le
      _ = _ := by unfold A; field_simp
  have hr : (A * radius x) ^ p ≤ (2/τ) ^ p * A^(k+1) := by
    have hb := Real.rpow_le_rpow (zero_le_one.trans ht) hu (show 0 ≤ p by unfold p; positivity)
    rw [Real.mul_rpow (show 0 ≤ 2/τ by positivity) (by positivity), ← Real.rpow_natCast_mul hAp.le,
      show (↑(2:ℕ):ℝ) * p = ((k+1:ℕ):ℝ) by unfold p; push_cast; ring,
      Real.rpow_natCast] at hb
    exact hb
  have hd := (sphereF_deriv_pos i (sq_pos_of_pos (zero_lt_one.trans_le ht))).le
  calc
    _ = C * (tilt τ x * Real.exp ((τ * n)^2 / (2 * τ))) := mul_assoc _ _ _
    _ ≤ C * (Real.exp (τ/2) * Real.exp (A * radius x)) :=
      mul_le_mul_of_nonneg_left (shell_exp hτ μ n x hx) hC.le
    _ = Real.exp (τ/2) * (C * Real.exp (A * radius x)) := by ring
    _ ≤ Real.exp (τ/2) * (((2/τ) ^ p * A^(k+1)) * deriv (sphereF i) ((A*radius x)^2)) :=
      mul_le_mul_of_nonneg_left ((h _ ht).trans (mul_le_mul_of_nonneg_right hr hd))
        (Real.exp_pos _).le
    _ = _ := by unfold A p; ring

private theorem sum_deriv_bound {k : ℕ} {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C)
    (i : Fin k) (h : ∀ t : ℝ, 1 ≤ t → C * Real.exp t ≤
      t ^ (((k : ℝ) + 1)/2) * deriv (sphereF i) (t^2)) (μ : FinitePrior Alt)
    (n : ℕ) (hn : 0 < n) (hA : 1 ≤ τ*n)
    (hm : 1/(n:ℝ)^2 < ∑ x ∈ shell μ n, tilted τ μ x) :
    C * Z τ μ * Real.exp ((τ * n)^2 / (2 * τ)) / (n:ℝ)^2 ≤
      (Real.exp (τ/2) * (2/τ) ^ (((k : ℝ) + 1)/2)) * (τ * n)^(k+1) * N i (τ*n) μ := by
  let B := C * Z τ μ * Real.exp ((τ * n)^2 / (2 * τ))
  let D := (Real.exp (τ/2) * (2/τ) ^ (((k : ℝ) + 1)/2)) * (τ * n)^(k+1)
  have hz := Z_pos τ μ
  have hp : 0 < B := by unfold B; positivity
  have hd : 0 < D := by unfold D; positivity
  have hs : B / (n:ℝ)^2 ≤ ∑ x ∈ shell μ n, B * tilted τ μ x := by
    rw [← Finset.mul_sum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hm.le hp.le
  apply hs.trans
  unfold N
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ x ∈ shell μ n, D *
    (μ.weight x * deriv (sphereF i) ((τ*n * radius x)^2))) (Finset.sum_le_sum ?_) ?_
  · intro x hx
    have hb := mul_le_mul_of_nonneg_left (sphere_deriv_bound hτ hC i h μ n hn hA x hx)
      (μ.nonneg x)
    unfold B tilted D
    convert hb using 1
    · field_simp
    · ring
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro x _ _
    have hr := radius_pos x
    exact mul_nonneg hd.le (mul_nonneg (μ.nonneg _)
      (sphereF_deriv_pos i (sq_pos_of_pos (by positivity))).le)

private theorem scale_cancel {k : ℕ} {C D τ n N' U : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hτ : 0 < τ) (hn : 0 < n)
    (hU : 0 < U) (hA : D/(C * τ^2) ≤ τ*n)
    (h : C * U / n^2 ≤ D * (τ * n)^(k+1) * N') :
    U/(τ*n)^(k+4) ≤ N' := by
  have ha := (div_le_iff₀ (by positivity : 0 < C * τ^2)).mp hA
  apply (mul_le_mul_iff_right₀ (show 0 < D * (τ*n)^(k+1) by positivity)).mp
  refine le_trans ?_ h
  rw [← mul_div_assoc, show k+4 = (k+1)+3 by omega, pow_add]
  field_simp
  rw [pow_add, pow_succ (τ*n) k]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ τ * n ^ 3 * (τ * n) ^ k by positivity)]

/-- `eq:scale` for the actual spherical likelihood. Escaping tilted
priors yield observation scales with the required exponential lower bound
on their mixture derivatives, on a subsequence of the original priors. -/
theorem choose_scale {k : ℕ} (i : Fin k) {τ : ℝ} (hτ : 0 < τ)
    {μ : ℕ → FinitePrior Alt} (he : Escapes τ μ) :
    ∃ (j : ℕ → ℕ) (A : ℕ → ℝ), StrictMono j ∧ Tendsto A atTop atTop ∧
      ∀ᶠ l in atTop, Z τ (μ (j l)) * Real.exp (A l ^ 2 / (2*τ)) / A l ^ (k+4) ≤
        N i (A l) (μ (j l)) := by
  obtain ⟨C, hC, h⟩ := derivative_lower i
  let D := Real.exp (τ/2) * (2/τ) ^ (((k : ℝ) + 1)/2)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨j, n, hj, hn, hm⟩ := select_shells he
  have hA : Tendsto (fun l => τ * (n l:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hτ (tendsto_natCast_atTop_atTop.comp hn)
  refine ⟨j, _, hj, hA, ?_⟩
  filter_upwards [hA.eventually (eventually_ge_atTop 1),
    hA.eventually (eventually_ge_atTop (D / (C * τ^2)))] with l hl hl'
  have hh := sum_deriv_bound hτ hC i h (μ (j l)) (n l) (hm l).1 hl (hm l).2
  rw [mul_assoc C] at hh
  exact scale_cancel hC hD hτ (Nat.cast_pos.mpr (hm l).1)
    (mul_pos (Z_pos _ _) (Real.exp_pos _)) hl' hh

end CLRT.Scale
