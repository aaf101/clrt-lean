module

public import CLRT.UpperLargeGeometry
public import CLRT.UpperStripMoment

/-!
# Gaussian integration in the large-angle region of Appendix `sec:logproof`

An exponential change of measure gives the finite-radius estimate
before any assumption about the choice of test or the significance regime.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
namespace CLRT.Upper
open FirstOrder Conditional Rates

variable {k n : ℕ} {α a b R v γ : ℝ}

private def weight (γ : ℝ) (p : Columns k) :=
  exp (γ * colSq p.1 / 2) * exp (γ * colSq p.2 / 2)

private theorem moment (k : ℕ) (hγ : γ < 1) :
    (∫ p : Columns k, weight γ p ∂columnsLaw 0 0) = ((1-γ)⁻¹)^k := by
  unfold columnsLaw weight
  rw [integral_prod_mul (fun z => exp (γ * colSq z / 2)) (fun z => exp (γ * colSq z / 2)),
    central_moment k hγ,← mul_pow,← sq,inv_pow,sq_sqrt (sub_nonneg.mpr hγ.le)]


private theorem point (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (p : Columns (n+2)) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (hR : 0 ≤ R) (he : a^2+b^2 = R^2)
    (hv : v ≤ 1/2) (ha : v*R^2 ≤ a^2) (hγ : 0 < γ) :
    ψ.reject p * expPair (a • u) (b • u) p -
      (clrtLevel n hα).1.reject p * expPair (a • u) (b • u) p ≤
        exp ((1-v)*R^2/(2*γ) + 2*R*√(knownCritical n α 0)) * weight γ p := by
  rw [← sub_mul,show (clrtLevel n hα).1.reject p = _ from
    clrt_reject (knownCritical_measurable n hα) p.1 p.2]
  have hx : 0 < expPair (a • u) (b • u) p := exp_pos _
  split
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ψ.bounds p).2) hx.le).trans
      (by unfold weight; positivity)
  · rename_i h
    rw [sub_zero]
    apply (mul_le_of_le_one_left hx.le (ψ.bounds p).2).trans
    unfold expPair weight
    rw [← exp_add,← exp_add,exp_le_exp,← add_div,← mul_add]
    have hl : knownCritical n α (colSq p.2) ≤ knownCritical n α 0 := cutoff_upper (n+1) hα (colSq p.2)
    exact large_projection p.1 p.2 u hu (cutoff_positive (n+1) hα 0) hR he hv ha hγ
      ((le_of_not_gt h).trans hl)


private theorem integrate_large (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (hR : 0 ≤ R) (he : a^2+b^2 = R^2)
    (hv : v ≤ 1/2) (ha : v*R^2 ≤ a^2) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
      exp (-(R^2/2) + (1-v)*R^2/(2*γ) + 2*R*√(knownCritical n α 0)) *
        ((1-γ)⁻¹)^(n+2) := by
  let I := pair_integrable (a • u) (b • u)
  have hi : Integrable (weight (k := n+2) γ) (columnsLaw 0 0) :=
    (central_integrable _ hγ.2).mul_prod (central_integrable _ hγ.2)
  have hm := integral_mono
    ((ψ.mul_integrable I).sub ((clrtLevel n hα).1.mul_integrable I))
    (hi.const_mul _) (fun p => point n hα ψ p u hu hR he hv ha hγ.1)
  rw [integral_sub' (ψ.mul_integrable I) ((clrtLevel n hα).1.mul_integrable I),
    integral_const_mul,moment (n+2) hγ.2] at hm
  rw [gain,pair_tilt,pair_tilt,← mul_sub,colSq_smul,colSq_smul,hu,mul_one,mul_one,he,
    add_assoc (-(R^2/2)),exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (exp_pos _).le


private theorem exponent_cost (hR : 2 ≤ R) (hv : v ∈ Icc (0:ℝ) (1/2)) :
    -(R^2/2) + (1-v)*R^2/(2*(1-1/R)) ≤ -v*R^2/2 + R := by
  have h : 0 < R := by linarith
  have hp : 0 < 1-1/R := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  have he : (-v*R^2/2+R - -(R^2/2)) * (2*(1-1/R)) =
      (1-v)*R^2 + (R-2) + v*R := by field_simp; ring
  rw [he]
  linarith only [hR,mul_nonneg hv.1 h.le]


/-- `sec:logproof`, From Integrability to Power. For every test, on
a² ≥ v R² the CLRT acceptance probability bounds the gain by an explicit
polynomial times exp(−v R²/2 + O(R)). The result even permits v = 1/2. -/
theorem large_angle (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (hR : 2 ≤ R) (he : a^2+b^2 = R^2)
    (hv : v ∈ Icc (0:ℝ) (1/2)) (ha : v*R^2 ≤ a^2) :
    gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
      exp (-v*R^2/2 + (1+2*√(knownCritical n α 0))*R) * R^(n+2) := by
  have h : 0 < R := by linarith
  have hg : 1-1/R ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one h).mpr (by linarith)),sub_lt_self _ (by positivity)⟩
  refine (integrate_large n hα ψ u hu h.le he hv.2 ha hg).trans ?_
  rw [sub_sub_cancel,show (1/R)⁻¹ = R by rw [one_div,inv_inv]]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [exponent_cost hR hv])

end CLRT.Upper

