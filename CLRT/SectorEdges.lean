module

public import CLRT.SectorAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate
namespace CLRT.Sector

private theorem gaussian (R t : ℝ) (z p : ℂ) (he : z*p = R) :
    Complex.exp (-(z^2)*(p*t)^2/2) = ↑(Real.exp (-((R*t)^2)/2)) := by
  rw [Complex.ofReal_exp]
  push_cast
  rw [← he]
  ring_nf

/-- The initial segment of the contour in `eq:continuation-sectors`. -/
theorem first_edge_eq (n : ℕ) (R : ℝ) (z p w : ℂ) (he : z*p = R) :
    z * firstEdge n (g n) z w p = edgeAverage 0 R (nearAmplitude n) (p,w) := by
  rw [firstEdge,edgeAverage,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [gaussian R t z p he,gaussWeight,nearAmplitude,pow_zero,one_mul]
  rw [← mul_assoc,he]
  ring

private theorem phase_eq (n : ℕ) :
    Complex.exp (((π:ℂ)*((n:ℂ)+3)/2)*Complex.I) = Complex.I^(n+3) := by
  rw [show ((π:ℂ)*((n:ℂ)+3)/2)*Complex.I =
    (↑(n+3:ℕ) : ℂ)*((π:ℂ)/2*Complex.I) by push_cast; ring,
    Complex.exp_natCast_mul,Complex.exp_pi_div_two_mul_I]

private theorem far_exp (R t : ℝ) (z e : ℂ) (he : z*e = Complex.I*R) :
    Complex.exp (-(z^2)*(1-(e*t)^2)/2) =
      Complex.exp (-(z^2)/2) * ↑(Real.exp (-((R*t)^2)/2)) := by
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  have h := congrArg (· ^ 2) he
  rw [mul_pow,mul_pow,Complex.I_sq] at h
  linear_combination (t:ℂ)^2/2 * h

private theorem far_pow (n : ℕ) (R t : ℝ) (z e : ℂ) (hz : z ≠ 0)
    (he : z*e = Complex.I*R) :
    z*e*(e*t)^(n+2) = Complex.I^(n+3)/z^(n+2) * R * (↑(R*t) : ℂ)^(n+2) := by
  rw [Complex.ofReal_mul,mul_pow,mul_pow]
  field_simp
  have h := congrArg (· ^ (n+2)) he
  rw [mul_pow,mul_pow] at h
  rw [he, show n+3 = (n+2)+1 by rfl, pow_succ]
  linear_combination Complex.I*R*(t:ℂ)^(n+2) * h


/-- Full phase and orientation of the terminal segment in
`eq:continuation-sectors`, including the vertical radius. -/
theorem last_edge_eq (n : ℕ) (R : ℝ) (z e w : ℂ) (hz : z ≠ 0)
    (he : z*e = Complex.I*R) :
    (↑(√(2/π)) : ℂ) * z * lastEdge n (g n) z w e =
      lambda n z * edgeAverage (n+2) R (farAmplitude n) (e,w) := by
  rw [lastEdge,edgeAverage,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [far_exp R t z e he,gaussWeight,Complex.ofReal_mul,Complex.ofReal_pow,
    farAmplitude,lambda,phase_eq]
  have h := far_pow n R t z e hz he
  rw [Complex.ofReal_mul] at h
  linear_combination (↑(√(2/π)) : ℂ) * Complex.exp (-(z^2)/2) *
    ↑(Real.exp (-((R*t)^2)/2)) * g n (w^2*(e*t)^2) *
    (Complex.sqrt (1-(e*t)^2))⁻¹ * h

end CLRT.Sector
