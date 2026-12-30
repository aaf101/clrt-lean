module

public import CLRT.Concentration
public import CLRT.GaussianGrowth

/-!
# Choosing the nuisance scale from the derivative-weighted priors

Appendix D.2 selects an actual maximizer on the dyadic grid. Its
normalization and growth estimates hold for each finite prior. No
assumption of convergence of the angular distribution is used in
this part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Nuisance
open Scale

variable {k : ℕ} {A τ M : ℝ} (i : Fin k) (μ : FinitePrior Alt)

/-- The Gaussian mass s_A(D) from `eq:scale-growth`. -/
def mass (A τ D : ℝ) : ℝ :=
  ∑ x : μ.indices, derivativeWeight i A μ x * Real.exp (-τ * (x.val.b / D)^2 / 2)

/-- The dyadic choice of B from `eq:scale-growth`. -/
def Best (A τ M : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, mass i μ A τ (2^j) / ((2:ℝ)^j)^M ≤ mass i μ A τ (2^m) / ((2:ℝ)^m)^M

theorem weight_nonneg (hA : 0 < A) (x : μ.indices) : 0 ≤ derivativeWeight i A μ x :=
  div_nonneg (mul_nonneg (μ.nonneg _) (sphereF_deriv_pos i
    (sq_pos_of_pos (mul_pos hA (radius_pos x)))).le) (N_pos i hA μ).le

theorem mass_pos (hA : 0 < A) (τ D : ℝ) : 0 < mass i μ A τ D := by
  obtain ⟨x,hx,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((derivativeWeight_total i hA μ).trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun y _ => mul_nonneg (weight_nonneg i μ hA y) (Real.exp_pos _).le)
    ⟨x,hx,mul_pos ((weight_nonneg i μ hA x).lt_of_ne hw.symm) (Real.exp_pos _)⟩

theorem mass_le (hA : 0 < A) (hτ : 0 < τ) (D : ℝ) : mass i μ A τ D ≤ 1 := by
  refine le_trans ?_ (derivativeWeight_total i hA μ).le
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (weight_nonneg i μ hA x)
    (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) (sq_nonneg _)) (by norm_num)

/-- Appendix D.2, `eq:scale-growth`. The supremum on the dyadic grid is attained. -/
theorem exists_best (hA : 0 < A) (hτ : 0 < τ) (hM : 0 < M) :
    ∃ m : ℕ, Best i μ A τ M m := by
  let f (j : ℕ) := mass i μ A τ (2^j) / ((2:ℝ)^j)^M
  have hf₀ : 0 < f 0 := div_pos (mass_pos i μ hA _ _) (by positivity)
  have ht : Tendsto (fun j : ℕ => ((2:ℝ)^j)^M) atTop atTop := by
    simp_rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm _ M,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hM)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (1 / f 0)))
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.range (N+1)) f
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨m, fun j => ?_⟩
  by_cases hj : j ≤ N
  · exact hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine le_trans ?_ (hm 0 (Finset.mem_range.mpr (Nat.succ_pos _)))
  rw [div_le_iff₀ (by positivity)]
  exact (mass_le i μ hA hτ _).trans
    ((div_le_iff₀' hf₀).mp (hN j (le_of_not_ge hj)))

/-- Probability of a bounded nuisance mean under Π in `eq:scale-growth`. -/
def cdf (A x : ℝ) :=
  ∑ t : μ.indices with t.val.b ≤ x, derivativeWeight i A μ t

private theorem cdf_mono (hA : 0 < A) : Monotone (cdf i μ A) := by
  intro x y h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.monotone_filter_right _ (fun t _ => fun ht => ht.trans h)
  exact fun t _ _ => weight_nonneg i μ hA t

private theorem cdf_le_mass (hA : 0 < A) (hτ : 0 < τ) {D : ℝ} (hD : 0 < D) :
    cdf i μ A D ≤ Real.exp (τ/2) * mass i μ A τ D := by
  unfold cdf mass
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hw := weight_nonneg i μ hA x
  split
  · rename_i hx
    have he : (x.val.b / D)^2 ≤ 1 :=
      pow_le_one₀ (div_nonneg x.val.hb hD.le) ((div_le_one hD).mpr hx)
    have h : 1 ≤ Real.exp (τ/2) * Real.exp (-τ * (x.val.b / D)^2 / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left he hτ.le]
    rw [mul_left_comm]
    exact le_mul_of_one_le_right hw h
  · positivity

def K (τ M : ℝ) := Real.exp (τ/2) * (2:ℝ)^M

theorem K_pos (τ M : ℝ) : 0 < K τ M := by unfold K; positivity

/-- `eq:scale-growth` before replacing the radius by max(1,s) B.
Rounding is permitted in both directions relative to B. -/
theorem cdf_bound (hA : 0 < A) (hτ : 0 < τ) (hM : 0 < M)
    {m : ℕ} (hm : Best i μ A τ M m) {x : ℝ} (hx : 1 ≤ x) :
    cdf i μ A x ≤ K τ M * (x / (2:ℝ)^m)^M * mass i μ A τ (2^m) := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  let B : ℝ := 2^m
  let D : ℝ := 2^(j+1)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hx' := zero_lt_one.trans_le hx
  have hDx : D ≤ 2 * x := by
    unfold D
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hj (by norm_num)
  have hc := (cdf_mono i μ hA hj'.le).trans (cdf_le_mass i μ hA hτ hD)
  have hm' : mass i μ A τ D ≤ mass i μ A τ B / B^M * D^M :=
    (div_le_iff₀ (by positivity : 0 < D^M)).mp (hm (j+1))
  refine hc.trans (mul_le_mul_of_nonneg_left (hm'.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD.le hDx hM.le)
      (div_nonneg (mass_pos i μ hA τ B).le (by positivity)))) (Real.exp_pos _).le |>.trans ?_)
  change Real.exp _ * (_ / B^M * (2*x)^M) ≤ K τ M * (x / B)^M * mass i μ A τ B
  rw [K, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx'.le, Real.div_rpow hx'.le hB.le]
  exact le_of_eq (by ring)

/-- `eq:scale-growth`. Exact normalization by the maximizing Gaussian mass. -/
theorem growth (hA : 0 < A) (hτ : 0 < τ) (hM : 0 < M)
    {m : ℕ} (hm : Best i μ A τ M m) (x : ℝ) (hx : 0 ≤ x) :
    cdf i μ A (x * 2^m) / mass i μ A τ (2^m) ≤ K τ M * (1+x)^M := by
  have hB : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hB' : (0:ℝ) < 2^m := by positivity
  have hy : 1 ≤ (1+x)*2^m := one_le_mul_of_one_le_of_one_le (by linarith) hB
  have hb := cdf_bound i μ hA hτ hM hm hy
  rw [mul_div_cancel_right₀ _ hB'.ne'] at hb
  rw [div_le_iff₀ (mass_pos i μ hA τ _)]
  exact (cdf_mono i μ hA (mul_le_mul_of_nonneg_right (by linarith : x ≤ 1+x) hB'.le)).trans hb

/-- `eq:scale-growth`. At a macroscopic radius sA this estimate
controls the original, unnormalized nuisance probabilities. -/
theorem upper_when_large (hA : 0 < A) (hτ : 0 < τ) (hM : 0 < M)
    {m : ℕ} (hm : Best i μ A τ M m) {s ε : ℝ} (hs : 1 ≤ s*A)
    (hε : 0 < ε) (hB : ε*A ≤ 2^m) :
    cdf i μ A (s*A) ≤ K τ M * (ε⁻¹)^M * s^M := by
  have hs' : 0 < s := pos_of_mul_pos_left (zero_lt_one.trans_le hs) hA.le
  have hp := (K_pos τ M).le
  refine (cdf_bound i μ hA hτ hM hm hs).trans ?_
  refine (mul_le_of_le_one_right (by positivity)
    (mass_le i μ hA hτ _)).trans ?_
  have hr : s*A/2^m ≤ ε⁻¹ * s := by
    rw [div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hB (show 0 ≤ ε⁻¹*s by positivity) using 1
    field_simp
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ ε⁻¹) hs'.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hM.le) hp

end CLRT.Nuisance
