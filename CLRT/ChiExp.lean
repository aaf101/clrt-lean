module

public import CLRT.ChiScaling

@[expose] public section
noncomputable section
open MeasureTheory

namespace CLRT

/-- `eq:calibration-large`. The dilation by √(1/2) gives an integrable
envelope for the complex calibration window on ‖w‖ ≤ 1/2. -/
theorem chi_exp_integrable (k : ℕ) :
    Integrable (fun d : ℝ => Real.exp (d/4)) (chiSqLaw k) := by
  have ha : 0 < Real.sqrt (1/2) := by positivity
  have h := chi_scale k (f := fun _ => 1) ha measurable_const
  have he (x : ℝ) : (1-(Real.sqrt (1/2))^2)*x/2 = x/4 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  simp only [integral_const, probReal_univ, one_smul, he, mul_one, integral_const_mul] at h
  by_contra hn
  rw [integral_undef hn, mul_zero] at h
  exact one_ne_zero h

end CLRT
