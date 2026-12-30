module

public import CLRT.KummerGrowth
public import CLRT.KummerODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Application of the uniform differential equation estimates to `eq:Kummerbound`. -/

@[expose] public section
noncomputable section
open Filter
namespace CLRT.Kummer

private theorem ode_shift (s : ℂ) (m : ℕ) (z : ℂ) :
    deriv (deriv (V (s+m))) z = (4*m + 4*s - 1 + z^2) * V (s+m) z := by
  rw [ode_V]
  ring

/-- `eq:Kummerbound`. The uniform free-solution approximation for the rescaled
Kummer function, including the imaginary axis. -/
theorem growth_V (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (s t : ℂ),
      ‖s‖ ≤ S → ‖t‖ ≤ T → 0 ≤ t.re →
      ‖V (s+m) t - Complex.cosh (2 * Real.sqrt m * t)‖ ≤
        C / Real.sqrt m * Real.exp (2 * Real.sqrt m * t.re) := by
  obtain ⟨C,hC,hg⟩ := growth S T hS hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with m hm
  intro s t hs ht hr
  exact hm s t (V (s+m)) hs ht hr (entire_V _) (entire_deriv_V _)
    (V_zero _) (deriv_V_zero _) (ode_shift s m)

private theorem undo_rescaling (s t : ℂ) {T : ℝ} (ht : ‖t‖ ≤ T) :
    Real.exp (-(T^2/2)) * ‖V s t‖ ≤ ‖M s (t^2)‖ ∧
    ‖M s (t^2)‖ ≤ Real.exp (T^2/2) * ‖V s t‖ := by
  have he : M s (t^2) = Complex.exp (t^2/2) * V s t := by
    rw [V,← mul_assoc,← Complex.exp_add,neg_div,add_neg_cancel,Complex.exp_zero,one_mul]
  have h : |(t^2/2).re| ≤ T^2/2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div,norm_pow,Complex.norm_two]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht _) (by norm_num)
  rw [he,norm_mul,Complex.norm_exp]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp h).1) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp h).2) (norm_nonneg _)⟩

/-- `eq:Kummerbound`. Explicit two-sided bounds for the original Kummer function
at large indices, uniformly when t has bounded norm and positive real part
bounded away from zero. -/
theorem growth_M (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ (s t : ℂ),
      ‖s‖ ≤ S → ‖t‖ ≤ T → a ≤ t.re →
      Real.exp (-(T^2/2)) / 8 * Real.exp (2 * Real.sqrt m * t.re) ≤ ‖M (s+m) (t^2)‖ ∧
      ‖M (s+m) (t^2)‖ ≤ 2 * Real.exp (T^2/2) * Real.exp (2 * Real.sqrt m * t.re) := by
  filter_upwards [growth_bounds S T hS hT ha] with m hm
  intro s t hs ht hr
  obtain ⟨hl,hu⟩ := hm s t (V (s+m)) hs ht hr (entire_V _) (entire_deriv_V _)
    (V_zero _) (deriv_V_zero _) (ode_shift s m)
  obtain ⟨h₁,h₂⟩ := undo_rescaling (s+m) t ht
  constructor
  · apply le_trans _ h₁
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
  · exact h₂.trans ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq (by ring))

end CLRT.Kummer
