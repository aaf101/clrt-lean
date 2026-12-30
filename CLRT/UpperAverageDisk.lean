module

public import CLRT.UpperSmallDisk

/-!
# Center estimate for a weighted directional average

In `sec:logproof`, a shrinking neighborhood can cost a power of its
radius. Multiplying by one extra power handles the zero endpoint as
well. On a smaller circle the polynomial factor is a fixed constant.
-/

@[expose] public section
noncomputable section

open Metric Set
namespace CLRT.Upper

private theorem from_sphere {f : ℂ → ℂ} {r M : ℝ} (k : ℕ) (hr : 0 < r)
    (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ‖z^k * f z‖ ≤ M) :
    ‖f 0‖ ≤ (r^k)⁻¹ * M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl (s := ball 0 r))
  · intro z hz
    rw [frontier_ball _ hr.ne',mem_sphere,dist_zero_right] at hz
    have h := hb z (by simpa only [mem_closedBall,dist_zero_right] using hz.le)
    rw [norm_mul,norm_pow,hz] at h
    exact (le_inv_mul_iff₀ (pow_pos hr k)).mpr h
  · exact subset_closure (mem_ball_self hr)

/-- `sec:logproof`. The exponential upper bound for a weighted average
carries over at the center with an arbitrarily small exponent loss. -/
theorem center_rate (k : ℕ) {c d : ℝ} (hc : 0 < c) (hd : d < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {K R : ℝ}, 0 < K → ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ K) →
      (∀ t ∈ Ioc (0:ℝ) 1, t^k * ‖f t‖ ≤ K * Real.exp (-c * R^2)) →
      ‖f 0‖ ≤ B*K * Real.exp (-d * R^2) := by
  obtain ⟨r,⟨hr,_⟩,hh⟩ := disk_rate hc hd
  refine ⟨(r^(k+1))⁻¹,by positivity,?_⟩
  intro K R hK f hf hb hs
  rw [mul_assoc]
  apply from_sphere (k+1) hr hf
  apply hh hK (fun z => z^(k+1) * f z) (by fun_prop)
  · intro z hz
    rw [norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb z hz)
    exact pow_le_one₀ (norm_nonneg _) (by simpa only [mem_closedBall,dist_zero_right] using hz)
  · intro t ht
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
    rcases ht.1.eq_or_lt with he | hp
    · rw [← he,zero_pow (Nat.succ_ne_zero _),zero_mul]
      positivity
    · rw [pow_succ',mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) ht.2).trans (hs t ⟨hp,ht.2⟩)

end CLRT.Upper
