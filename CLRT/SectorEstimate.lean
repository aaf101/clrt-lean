module

public import CLRT.SectorEdges
public import CLRT.SectorMiddle
public import CLRT.SectorContour
public import CLRT.SectorRadialIntegral
public import CLRT.SectorReduction
import Mathlib.Tactic.Linarith

/-!
# Uniform sector expansion and the bounded case of Lemma 1

The two endpoint terms are estimated after taking out the common factor
w^(n+1). This avoids division at the degenerate semiaxis w = 0.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric Real
open scoped ComplexConjugate
namespace CLRT.Sector

private theorem collect_terms {a b c d g L W : ℂ} {ε : ℝ}
    (ha : ‖a - g‖ ≤ ε/2) (hb : b = L*d) (hd : ‖d-1‖ ≤ ε/2)
    (hc : ‖c‖ ≤ ε/2*(1 + ‖L‖)) :
    ‖(a+b+c)*W - W*g - L*W‖ ≤ ε*((1+‖L‖)*‖W‖) := by
  rw [hb, show (a+L*d+c)*W - W*g - L*W = ((a-g)+L*(d-1)+c)*W by ring, norm_mul,
    ← mul_assoc ε]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hc).trans ?_)
  rw [norm_mul]
  linarith only [ha,mul_le_mul_of_nonneg_left hd (norm_nonneg L)]

private theorem direction {u : ℝ} (hu : u ∈ Icc (-(π/2)) (π/2)) :
    let q := Complex.exp (((π:ℂ)/4 + u/2)*Complex.I)
    ‖q‖ = 1 ∧ 0 ≤ q.re ∧ 0 ≤ q.im := by
  dsimp only
  rw [show (π:ℂ)/4 + u/2 = ↑(π/4+u/2) by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h := Real.pi_pos
  exact ⟨rfl,Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1],by linarith [hu.2]⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])⟩

/-- `eq:continuation-sectors` in the form used for `lem:exact`.
The radius threshold is uniform in both the angle and the bounded semiaxis. -/
theorem estimate (n : ℕ) : Estimate n := by
  intro K hK ε hε
  filter_upwards [near_uniform n K (half_pos hε), far_uniform n K (half_pos hε),
    middle_estimate n hK (half_pos hε),eventually_gt_atTop (0:ℝ)] with R h₁ h₂ hm hR
  intro u hu w hw
  let q := Complex.exp (((π:ℂ)/4 + u/2)*Complex.I)
  let z := (R:ℂ)*q
  have hq : ‖q‖ = 1 ∧ 0 ≤ q.re ∧ 0 ≤ q.im := direction hu
  have hp : ‖conj q‖ = 1 := by rw [RCLike.norm_conj,hq.1]
  have he : ‖Complex.I*conj q‖ = 1 := by rw [norm_mul,Complex.norm_I,hp,one_mul]
  have hz : z*conj q = R := by
    rw [show z = R*q by rfl,mul_assoc,Complex.mul_conj',hq.1]; simp
  have hnz : z ≠ 0 := left_ne_zero_of_mul (hz ▸ (by exact_mod_cast hR.ne') : z*conj q ≠ 0)
  have hi : z*(Complex.I*conj q) = Complex.I*R := by rw [mul_left_comm,hz]
  have hd : Differentiable ℂ (g n) := fun x => (g_analytic n x).differentiableAt
  have hd' := deform n (g n) hd z w hp hq.2.1 (by rw [Complex.conj_im]; exact neg_nonpos.mpr hq.2.2)
  have hw' := mem_closedBall_zero_iff.mpr hw
  change ‖ellipsoid n (z,w) - radialCDF n w - lambda n z*w^(n+1)‖ ≤
    ε*((1+‖lambda n z‖)*‖w‖^(n+1))
  rw [ellipsoid_integral,hd',radial_eq,mul_right_comm _ (w^(n+1)),mul_add,mul_add,← norm_pow]
  apply collect_terms _ (last_edge_eq n R z _ w hnz hi)
    (h₂ (_,w) ⟨mem_sphere_zero_iff_norm.mpr he,hw'⟩) (hm q hq.1 hq.2.1 hq.2.2 w hw)
  rw [mul_assoc,first_edge_eq n R z _ w hz]
  exact h₁ (_,w) ⟨mem_sphere_zero_iff_norm.mpr hp,hw'⟩


/-- `lem:exact` for probability measures in the closed quadrant. -/
theorem exact_for_probabilities (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ExactForProbabilities n α := exact_of_estimate n hα (estimate n)

/-- `lem:positive`. Only the growing-normalizer case remains. -/
theorem dual_iff_escape (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {ξ τ : ℝ} (hξ : 0 ≤ ξ) (hτ : 0 < τ) :
    DualBound n hα ξ τ ↔
      ∀ μ, Scale.GrowingScale (0 : Fin (n+2)) τ μ →
        ¬ Tendsto (fun j => dualRatio n hα ξ τ (μ j)) atTop (𝓝 0) :=
  dual_iff_growing n hα hξ hτ (estimate n)

end CLRT.Sector
