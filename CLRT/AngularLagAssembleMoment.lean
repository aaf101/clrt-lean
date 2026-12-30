module

public import CLRT.AngularLagSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform angular moments on the outer lag interval

For a fixed lower bound on the remaining scale, both endpoints of
each moving segment belong to one compact interval. The moment
bound controls the segment and its change on the common triangle.
-/

@[expose] public section
noncomputable section

open Set CLRT.Kummer
namespace CLRT.Volterra

variable {a S v d p q U L ξ r K C ρ : ℝ} {s : ℂ}

/-- `lem:flat`. A common constant controls the moments and the extra
segment when both endpoints move with the lag. -/
theorem lag_moments (hp : p ∈ Ioo (0:ℝ) (1/2)) (ha : 0 < a) (hv : 0 < v) (S : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℂ) (L d U q : ℝ), -1+p ≤ s.re → s.re ≤ -p →
      d+a ≤ L → L ≤ S → U ∈ Icc 0 q → ∀ j : ℕ, ∀ ξ ∈ Icc (0:ℝ) d,
      ‖moment s (v*(L-ξ)) U j‖ ≤ K*(1+q)*(v*(L-ξ))^j ∧
      ∀ r ∈ Icc (0:ℝ) (d-ξ),
        ‖moment s (v*(L-ξ)) U j - moment s (v*(L-(ξ+r))) U j‖ ≤
          K * Real.exp (-(v*(L-(ξ+r)))*U/2) * (v*(L-ξ))^j := by
  obtain ⟨K,hK,h⟩ := Kummer.moment_bound hp (mul_pos hv ha) (le_max_left (v*a) (v*S))
  refine ⟨K,hK,?_⟩
  intro s L d U q hs hs' hL hS hU j ξ hξ
  have h₁ : v*(L-ξ) ≤ max (v*a) (v*S) :=
    (mul_le_mul_of_nonneg_left ((sub_le_self L hξ.1).trans hS) hv.le).trans (le_max_right _ _)
  have h₂ : v*a ≤ v*(L-ξ) := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hv.le
  have h₃ := h s hs hs' U hU.1
  constructor
  · have hb := (mul_pos hv ha).trans_le h₂
    exact (h₃ _ _ h₂ le_rfl h₁ j).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hU.2) hK.le) (pow_nonneg hb.le j))
  · intro r hr
    have h₄ : a ≤ L-(ξ+r) := by linarith [hr.2]
    have h₅ : L-(ξ+r) ≤ L-ξ := by linarith [hr.1]
    exact (h₃ _ _ (mul_le_mul_of_nonneg_left h₄ hv.le)
      (mul_le_mul_of_nonneg_left h₅ hv.le) h₁ j).2

private theorem lag_pair {X Y : ℂ} {P T H : ℝ} (hT : 0 ≤ T)
    (hX : ‖X‖ * P ≤ H) (hY : ‖Y‖ ≤ T * P) : ‖X * Y‖ ≤ H*T := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hY (norm_nonneg _)).trans ?_
  rw [mul_comm T,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hX hT

/-- `lem:flat`. The calibration error has the first exponential rate
in the minimum, uniformly in the moment index. -/
theorem lag_calibration_product {X Y : ℂ} {P H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hX : ‖X‖ * P ≤ H * Real.exp (-q*d/2)) (hY : ‖Y‖ ≤ T * P) (z : ℝ) :
    ‖X*Y‖ ≤ H*T * Real.exp (-min (d*q) z/2) := by
  refine (lag_pair hT hX hY).trans ?_
  rw [mul_right_comm H]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hH hT)
  apply Real.exp_le_exp.mpr
  linarith [min_le_left (d*q) z]

/-- `lem:flat`. Above the diagonal ξ + r = d the Laplace factors alone
give the first rate in the minimum. -/
theorem lag_tail_product {X Y : ℂ} {P H T : ℝ} (hq : 0 ≤ q) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hr : d-ξ ≤ r) (hX : ‖X‖ * P ≤ H) (hY : ‖Y‖ ≤ T * P) (z : ℝ) :
    Real.exp (-q*(ξ+r)/2) * ‖X*Y‖ ≤ H*T * Real.exp (-min (d*q) z/2) := by
  rw [mul_comm (Real.exp _)]
  refine mul_le_mul (lag_pair hT hX hY) ?_ (Real.exp_pos _).le (mul_nonneg hH hT)
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right (show d ≤ ξ+r by linarith) hq
  linarith [min_le_left (d*q) z]

end CLRT.Volterra
