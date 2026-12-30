module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of upper endpoint in the triangular part of `lem:flat`. -/

@[expose] public section
noncomputable section
open Set
namespace CLRT.Volterra

/-- The outer exponential offsets the movement from ξ to the common
lag ξ+r. The bound is uniform in the coefficient index and the lag. -/
theorem assemble_cross {d q U v L C K ρ ξ r : ℝ} {j : ℕ} {Z m₁ m₂ : ℂ}
    (hU : U ∈ Icc 0 q) (hv : v ∈ Ioo (0:ℝ) 1) (hL : d < L)
    (hC : 0 < C) (hK : 0 < K) (hρ : 0 < ρ)
    (hξ : ξ ∈ Icc 0 d) (hr : r ∈ Icc 0 (d-ξ))
    (hz : ‖Z‖ * (v*(L-ξ))^j ≤ C*ρ^j)
    (hm : ‖m₁-m₂‖ ≤ K*Real.exp (-(v*(L-(ξ+r)))*U/2)*(v*(L-ξ))^j) :
    Real.exp (-q*(ξ+r)/2) * ‖Z*(m₁-m₂)‖ ≤
      C*ρ^j*(K*(1+q))*Real.exp (-min (d*q) (v*U*L)/2) := by
  have hu : v*U ≤ q := (mul_le_of_le_one_left hU.1 hv.2.le).trans hU.2
  have he : -q*(ξ+r)/2 + -(v*(L-(ξ+r)))*U/2 ≤ -min (d*q) (v*U*L)/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hξ.1 hr.1),
      min_le_right (d*q) (v*U*L)]
  have hp := hU.1.trans hU.2
  have h₀ := mul_pos hv.1 (sub_pos.mpr (hξ.2.trans_lt hL))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    (Real.exp_pos _).le).trans ?_
  calc
    _ = (‖Z‖ * (v*(L-ξ))^j) * K *
        Real.exp (-q*(ξ+r)/2 + -(v*(L-(ξ+r)))*U/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul hz
      (le_mul_of_one_le_right hK.le (le_add_of_nonneg_right hp)) hK.le (by positivity))
      (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

end CLRT.Volterra
