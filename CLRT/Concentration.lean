module

public import CLRT.Scale

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
namespace CLRT.Scale

variable {k : ℕ}

theorem derivative_upper (i : Fin k) {t : ℝ} (ht : 0 < t) :
    deriv (sphereF i) (t^2) ≤ Real.exp t := by
  let j : Fin (k+2) := ⟨0, by omega⟩
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h : sphereF j (t^2) ≤ Real.exp t := by
    unfold sphereF
    rw [Real.sqrt_sq ht.le]
    refine (integral_mono_of_nonneg ?_ (integrable_const (Real.exp t)) ?_).trans_eq (by simp)
    · exact ae_of_all _ fun _ => (Real.exp_pos _).le
    filter_upwards [directions_unit j] with u hu
    have hb : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right ht.le (by nlinarith))
  rw [(sphereF_hasDerivAt i j (sq_pos_of_pos ht)).deriv]
  exact (div_le_self (sphereF_pos j (sq_nonneg _)).le (by linarith)).trans h

private theorem penalty {A τ δ R : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (hδ : 0 < δ) (hR : δ ≤ |R / A - 1 / τ|) :
    A * R ≤ τ * R ^ 2 / 2 + A ^ 2 / (2 * τ) - τ * δ ^ 2 / 2 * A ^ 2 := by
  have hd : δ * A ≤ |R - A / τ| := by
    rw [show R / A - 1 / τ = (R - A/τ) / A by field_simp,
      abs_div, abs_of_pos hA, le_div_iff₀ hA] at hR
    exact hR
  have hs := pow_le_pow_left₀ (mul_nonneg hδ.le hA.le) hd 2
  rw [sq_abs] at hs
  have he : A * R = τ * R ^ 2 / 2 + A ^ 2 / (2 * τ) - τ/2 * (R-A/τ)^2 := by
    field_simp
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hs hτ.le]

private theorem exp_absorb (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, Real.exp (-c * A^2) * A ^ m ≤ Real.exp (-(c/2) * A^2) := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop m).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2/c)] with A h hA hA'
  have hm : A ^ m ≤ Real.exp A := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos hA m)).mp h
  have hs := (div_le_iff₀ hc).mp hA'
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hs hA.le]

/-- The probability Π in `sec:escape` at scale A. -/
def derivativeWeight (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) (x : μ.indices) :=
  μ.weight x * deriv (sphereF i) ((A*radius x)^2) / N i A μ

theorem N_pos (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt) : 0 < N i A μ := by
  have hd (x : μ.indices) := sphereF_deriv_pos i (sq_pos_of_pos (mul_pos hA (radius_pos x)))
  obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (hd j).le)
    ⟨x, hx, mul_pos (lt_of_le_of_ne (μ.nonneg x) hn.symm) (hd x)⟩

theorem derivativeWeight_total (i : Fin k) {A : ℝ} (hA : 0 < A) (μ : FinitePrior Alt) :
    ∑ x, derivativeWeight i A μ x = 1 := by
  simp only [derivativeWeight, ← Finset.sum_div]
  exact div_self (N_pos i hA μ).ne'

private theorem tail_slice (i : Fin k) {A τ δ : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (hδ : 0 < δ) (μ : FinitePrior Alt) (S : Finset μ.indices)
    (hS : ∀ x ∈ S, δ ≤ |radius x / A - 1/τ|) :
    ∑ x ∈ S, μ.weight x * deriv (sphereF i) ((A * radius x)^2) ≤
      Z τ μ * Real.exp (A^2 / (2*τ)) * Real.exp (-(τ * δ^2/2) * A^2) := by
  unfold Z tiltNormalizer
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) ?_)
  · intro x hx
    rw [mul_assoc (μ.weight x), mul_assoc (μ.weight x)]
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    apply (derivative_upper i (mul_pos hA (radius_pos x))).trans
    have hsq : radius x ^ 2 = x.val.a ^ 2 + x.val.b ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [tilt, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hsq, neg_mul, ← sub_eq_add_neg]
    exact penalty hA hτ hδ (hS x hx)
  · intro x _ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (μ.nonneg x) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Appendix B.3, `eq:scale`. Concentration is exponential in A² for
the derivative weights. The coefficient is uniform over the prior and
the set as long as the scale inequality holds. -/
theorem concentration (i : Fin k) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2 / (2*τ)) / A^(k+4) ≤ N i A μ →
      ∀ S : Finset μ.indices, (∀ x ∈ S, δ ≤ |radius x / A - 1/τ|) →
      ∑ x ∈ S, derivativeWeight i A μ x ≤ Real.exp (-(τ*δ^2/4) * A^2) := by
  filter_upwards [exp_absorb (k+4) (show 0 < τ * δ^2/2 by positivity),
    eventually_gt_atTop (0:ℝ)] with A ha hA
  intro μ hs S hS
  have h₁ := tail_slice i hA hτ hδ μ S hS
  have h₂ := (div_le_iff₀ (pow_pos hA (k+4))).mp hs
  have hn := N_pos i hA μ
  simp only [derivativeWeight, ← Finset.sum_div, div_le_iff₀ hn]
  refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_)
  rw [show τ * δ^2 / 2 / 2 = τ * δ^2 / 4 by ring] at ha
  rw [mul_assoc, mul_comm (A^(k+4)), mul_comm (Real.exp (-(τ*δ^2/4) * A^2))]
  exact mul_le_mul_of_nonneg_left ha hn.le

end CLRT.Scale
