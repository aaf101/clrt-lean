module

public import CLRT.Sector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact phase and amplitude of the second endpoint term

Appendix B.1, `eq:continuation-sectors`. On the upper semicircle,
the selected radii make the phase zero modulo 2π at the imaginary axis.
The rotation is trivial before that axis and removes the phase afterwards.
-/

@[expose] public section
noncomputable section
open Real
namespace CLRT.Sector

theorem rotate_left (n : ℕ) (R : ℝ) {u : ℝ} (hu : u ≤ 0) :
    rotate n R u = 1 := by
  simp [rotate, max_eq_right hu, phase]

theorem rotate_cancel (n : ℕ) (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    wave n R u * rotate n R u ^ (n+1) = ↑(amp n R u) := by
  have hn : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [wave,rotate,max_eq_left hu,← Complex.exp_natCast_mul,mul_assoc,← Complex.exp_add]
  push_cast
  rw [show (phase n R u:ℂ) * Complex.I +
      ((n:ℂ)+1)* (-(phase n R u:ℂ) / ((n:ℂ)+1) * Complex.I) = 0 by
        field_simp; ring,Complex.exp_zero,mul_one]

private theorem point_square (R u : ℝ) :
    point R u ^ 2 = (R:ℂ)^2 * (-↑(Real.sin u) + ↑(Real.cos u) * Complex.I) := by
  rw [point,mul_pow,← Complex.exp_natCast_mul]
  push_cast
  rw [show (2:ℂ) * (((π:ℂ)/4 + u/2) * Complex.I) =
    (π:ℂ)/2 * Complex.I + (u:ℂ) * Complex.I by ring,
    Complex.exp_add,Complex.exp_pi_div_two_mul_I,Complex.exp_mul_I]
  rw [mul_add Complex.I, ← mul_assoc Complex.I _ Complex.I, mul_comm Complex.I (Complex.sin _),
    mul_assoc (Complex.sin _), ← sq, Complex.I_sq]
  ring

private theorem phase_eq (n j : ℕ) (u : ℝ) :
    let R := radius n j
    (((π:ℂ)*((n:ℂ)+3)/2)*Complex.I) + (-(point R u ^ 2)/2) -
      ↑(n+2 : ℕ) * (((π:ℂ)/4 + u/2) * Complex.I) +
      (j:ℂ) * (2 * (π:ℂ) * Complex.I) =
      ↑(R^2 * Real.sin u/2 : ℝ) + ↑(phase n R u)*Complex.I := by
  have hr : (radius n j)^2 = 4*π*j + π*((n:ℝ)+4)/2 :=
    Real.sq_sqrt (by positivity)
  have hr' := congrArg Complex.ofReal hr
  dsimp only
  rw [point_square,phase]
  push_cast at hr' ⊢
  rw [hr']
  ring

/-- The sector term λ evaluated at the chosen radii has exactly the
unwrapped phase used by the continuous rotation. -/
theorem wave_eq (n j : ℕ) (u : ℝ) :
    wave n (radius n j) u = lambda n (point (radius n j) u) := by
  have h := congrArg Complex.exp (phase_eq n j u)
  rw [Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one,Complex.exp_sub,
    Complex.exp_add,Complex.exp_natCast_mul,Complex.exp_add] at h
  rw [wave,amp,lambda,point,mul_pow _ _ (n+2)]
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp]
  change _ = (√(2/π) : ℝ) * Complex.exp (((π:ℂ)*((n:ℂ)+3)/2)*Complex.I) *
    Complex.exp (-(point (radius n j) u ^ 2)/2) / _
  rw [mul_assoc, mul_div_mul_comm,h]
  ring

end CLRT.Sector
