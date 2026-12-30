module

public import CLRT.LaplaceApproxBound
public import CLRT.LaplaceInversion
public import CLRT.LaplaceDensity
import Mathlib.Tactic.Positivity

/-!
# The Lagrange inversion error in the calibration expansion

On a common interior disk compare the convergent Lagrange sum for the
fixed point with the Laplace transform of the inverse density. The
sum of the differences is exponentially small by the product bound.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Topology
namespace CLRT.Laplace

variable {B : ℂ → ℂ → ℂ} {R d : ℝ}

/-- `lem:cal`. An approximate fixed point anywhere in the half-radius
disk differs from the transform of the inverse density by at most
three times its residual plus a uniform exponentially small error. -/
theorem inverse_error (hR : 0 < R) (hB : Regular (ball 0 R) (ball 0 1) B)
    (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ in atTop, ∀ z ∈ closedBall (0:ℂ) (R/2),
      ‖z - LT t d (inverseDensity B)‖ ≤
        3 * ‖z - LT t d (B z)‖ + M * Real.exp (-t*d) := by
  have hρ := half_pos hR
  have hr := half_lt_self hR
  obtain ⟨K,hK,hb,hs⟩ := hB.uniform_LT hd hρ hr
  let M := ∑' j : ℕ, E d (R/2) K j / (R/2)^j
  have hm : 0 ≤ M := tsum_nonneg (fun j => div_nonneg
    (E_nonneg hd.1 hρ hK j) (pow_nonneg hρ.le j))
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop 0] with t hsmall ht
  have ha := (hB.analytic_LT t hd).mono (closedBall_subset_ball (x := (0:ℂ)) hr)
  obtain ⟨w,⟨hw,hfix⟩,_⟩ := lagrange_fixedPoint hρ ha hsmall
  have h₁ := lagrange_inversion hρ ha hsmall hw hfix
  have h₂ := inverseDensity_LT hR hB t hd
  have herr : ‖w - LT t d (inverseDensity B)‖ ≤ M * Real.exp (-t*d) :=
    (h₁.sub h₂).norm_le_of_bounded ((E_summable d K hρ).hasSum.mul_right _)
      (LT_product_coeff hB hd ht hρ hr hK hb hsmall)
  intro z hz
  exact (norm_sub_le_norm_sub_add_norm_sub z w _).trans
    (add_le_add (lagrange_error hρ ha hsmall hw hfix hz)
      (herr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.exp_pos _).le)))

end CLRT.Laplace
