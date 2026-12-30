module

public import CLRT.ReserveShellBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Absorption of the negative part for the invariant lower bound. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Reserve.Shell
open Conditional Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b c l L M η z : ℝ}

/-- An exponential tail beats the fourth power used in both invariant changes. -/
theorem exp_bound {H D : ℝ} (hD : 0 < D) (M : ℝ) :
    ∀ᶠ b : ℝ in atTop, M * Real.exp (H^2/2-b) * (1+b)^4 ≤ D := by
  have ht : Tendsto (fun b : ℝ => 1+b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht).const_mul
    (M*Real.exp (H^2/2+1))
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hD)] with b hb
  refine le_trans ?_ hb.le
  dsimp only [Function.comp_apply]
  rw [show H^2/2-b = (H^2/2+1) + -(1+b) by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem absorb (n : ℕ) (hη : 0 < η) (hM : 0 < M) {D : ℝ} (hD : 0 < D) (z : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ a, 0 < a → a ≤ 3*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      (gaussian (b • u)).real (low n b η) * (M*a^2*Real.exp (M*a)) ≤ D * shape a b z := by
  let H := (3*M+1)/η
  have hH : 0 < H := by unfold H; positivity
  have he : H*η = 3*M+1 := div_mul_cancel₀ _ hη.ne'
  filter_upwards [exp_bound (H := H) hD M,eventually_ge_atTop (0:ℝ)] with b h hb
  intro a ha hab u hu
  have hj : H^2/2-H*η*b + M*a ≤ H^2/2-b := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hab hM.le]
  calc
    _ ≤ Real.exp (H^2/2-H*η*b) * (M*a^2*Real.exp (M*a)) :=
      mul_le_mul_of_nonneg_right (low_mass hu b η hH) (by positivity)
    _ = M * Real.exp (H^2/2-H*η*b + M*a) * a^2 := by rw [Real.exp_add]; ring
    _ ≤ M * Real.exp (H^2/2-b) * a^2 := by gcongr
    _ ≤ D * shape a b z := by
      unfold shape
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      calc
        _ = M*Real.exp (H^2/2-b)*(1+b)^4*a^2 := by ring
        _ ≤ D*a^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _)

end CLRT.Reserve.Shell
