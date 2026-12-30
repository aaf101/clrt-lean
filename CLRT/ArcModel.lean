module

public import CLRT.ArcEstimate
public import CLRT.ResidualCDF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory
namespace CLRT

/-- Appendix B.1, `lem:exact`. This is Dₓ(h) with y = √x and
ν = (n+1)/2. The CDF uses the residual radial coordinate. -/
def arcModel (n : ℕ) (α y : ℝ) (h : ℂ) : ℂ :=
  radialCDF n (y * Complex.exp (h/2)) +
  (1 - α - radialCDF n y) * Complex.exp (((n:ℂ)+1)/2 * h) - (1-α)

private theorem arcModel_zero (n : ℕ) (α y : ℝ) : arcModel n α y 0 = 0 := by
  simp [arcModel]

private theorem arcModel_deriv (n : ℕ) (α y : ℝ) (h : ℂ) :
    HasDerivAt (arcModel n α y)
      (deriv (radialCDF n) (y * Complex.exp (h/2)) * (y * (Complex.exp (h/2) * (1/2))) +
      (1 - α - radialCDF n y) * (Complex.exp (((n:ℂ)+1)/2 * h) * (((n:ℂ)+1)/2 * 1))) h := by
  have h₁ := (((hasDerivAt_id' h).div_const 2).cexp.const_mul (y:ℂ))
  have h₂ := ((hasDerivAt_id' h).const_mul (((n:ℂ)+1)/2)).cexp
  exact ((((radialCDF_analytic n _).differentiableAt.hasDerivAt.comp h h₁).add
    (h₂.const_mul (1 - α - radialCDF n y))).sub_const _)


private theorem arcModel_continuous_deriv (n : ℕ) (α Y : ℝ) :
    Continuous (fun p : Icc (0:ℝ) Y × ℂ => deriv (arcModel n α p.1) p.2) := by
  have hc : Continuous (radialCDF n) := continuous_iff_continuousAt.mpr
    (fun x => (radialCDF_analytic n x).continuousAt)
  have hd : Continuous (deriv (radialCDF n)) := continuous_iff_continuousAt.mpr
    (fun x => (radialCDF_analytic n x).deriv.continuousAt)
  simp only [(arcModel_deriv n α _ _).deriv]
  fun_prop

private theorem arcModel_slope (n : ℕ) (α y : ℝ) :
    (deriv (arcModel n α y) 0).re =
      (deriv (radialCDF n) (y:ℂ)).re * (y/2) +
      (1 - α - (radialCDF n y).re) * (((n:ℝ)+1)/2) := by
  rw [(arcModel_deriv n α y 0).deriv]
  simp [Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
  exact Or.inl (by ring)


/-- The limiting equation has a simple zero even at the endpoint
y = 0. For y > 0 the contribution from the marginal density is positive. -/
theorem arcModel_simple (n : ℕ) {α Y : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hY : (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α) (y : Icc (0:ℝ) Y) :
    deriv (arcModel n α y) 0 ≠ 0 := by
  suffices h : 0 < (deriv (arcModel n α y) 0).re by
    intro he
    rw [he,Complex.zero_re] at h
    exact lt_irrefl _ h
  rw [arcModel_slope]
  rcases y.property.1.eq_or_lt with hy | hy
  · rw [← hy, Complex.ofReal_zero,radialCDF_zero, Complex.zero_re, zero_div,
      mul_zero, zero_add, sub_zero]
    exact mul_pos (sub_pos.mpr hα.2) (by positivity)
  have hF : (chiSqLaw (n+1)).real (Iic (y.val^2)) ≤ 1 - α := by
    rw [← hY]
    exact measureReal_mono (Iic_subset_Iic.mpr (pow_le_pow_left₀ hy.le y.property.2 2))
  have he : 0 ≤ 1 - α - (radialCDF n y).re := by
    rw [radialCDF_real n hy,Complex.ofReal_re]
    exact sub_nonneg.mpr hF
  exact add_pos_of_pos_of_nonneg (mul_pos (radialCDF_deriv_pos n hy) (half_pos hy))
    (mul_nonneg he (by positivity))


/-- `eq:continuation-sectors`, after rotation of the center. No
assumptions on derivatives or exact solutions are part of this estimate. -/
def RotatedEstimate (n : ℕ) (α : ℝ) : Prop :=
  ∀ Y : ℝ, 0 < Y → (chiSqLaw (n+1)).real (Iic (Y^2)) = 1-α →
    ArcApproximation n α (fun y : Icc (0:ℝ) Y => arcModel n α y)

/-- From the single uniform estimate to the full continuation in
`lem:exact`, using the actual CLRT calibration. -/
theorem calibrationPath_of_rotated (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (he : RotatedEstimate n α) : CalibrationPath n α := by
  obtain ⟨X,⟨hx,hF⟩,_⟩ := Calibration.exists_unique_marginal (residualCalibration n) hα
  have hY : (chiSqLaw (n+1)).real (Iic ((Real.sqrt X)^2)) = 1-α := by
    rw [Real.sq_sqrt hx.le]
    exact hF
  apply calibrationPath_of_trials n hα
  apply trials_of_approx (D := fun y : Icc (0:ℝ) (Real.sqrt X) => arcModel n α y)
    (fun y => arcModel_zero n α y) (arcModel_simple n hα hY)
    (arcModel_continuous_deriv n α _) _ (he _ (Real.sqrt_pos_of_pos hx) hY)
  exact fun y h => (arcModel_deriv n α y h).differentiableAt

end CLRT
