module

public import CLRT.ReserveDefs
public import CLRT.SwitchLaw
public import CLRT.Mixture
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The conditional null law and the sign-averaged likelihood in `sec:invariant`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CLRT.Reserve
open Oracle Conditional

variable {n : ℕ} {a b α : ℝ} {u : Fin (n+2) → ℝ} {ψ φ : Test Data}
  {Δ : ℝ → ℝ × ℝ → ℝ}

theorem yd_integral (T : Fin (n+2) → ℝ) (hT : 0 < colSq T)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    (∫ S, g (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S) ∂gaussian 0) =
      ∫ p, g p ∂ydLaw n := by
  unfold ydLaw
  rw [← Switch.joint_squares (lineUnit T) (lineUnit_unit T hT),
    integral_map_of_stronglyMeasurable (by unfold perp colDot colSq; fun_prop)
      hg.stronglyMeasurable]

/-- `sec:invariant`. Equal conditional null mass transfers conditional similarity. -/
theorem conditional_transfer
    (hm : Measurable (Function.uncurry Δ))
    (hΔ : ∀ S T : Fin (n+2) → ℝ, 0 < colSq T →
      (asTest ψ _).reject (S,T) - (asTest φ _).reject (S,T) =
        Δ (Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2,perp (lineUnit T) S))
    (he : ∀ t, ∫ p, Δ t p ∂ydLaw n = 0)
    (hs : CondSimilar α (asTest φ (n+2))) : CondSimilar α (asTest ψ (n+2)) := by
  intro m
  filter_upwards [hs m, (gaussian_ac m 0).ae_le (norm_positive_ae 0)] with T hφ hT
  have hi (τ : Test Data) : Integrable (fun S => (asTest τ _).reject (S,T)) (gaussian 0) := by
    let τ' : Test (Fin (n+2) → ℝ) :=
      ⟨fun S => (asTest τ _).reject (S,T),
        (asTest τ _).measurable.comp (measurable_id.prodMk measurable_const),fun _ => τ.bounds _⟩
    exact τ'.integrable _
  rw [← hφ, ← sub_eq_zero]
  unfold conditionalRejection
  rw [← integral_sub (hi ψ) (hi φ)]
  simp_rw [fun S => hΔ S T hT]
  exact (yd_integral T hT (g := Δ _) (hm.comp (measurable_const.prodMk measurable_id))).trans
    (he _)

/-- The two directional weights may be interchanged when the projection is negative. -/
theorem signed_kernel (a b : ℝ) (S T : Fin (n+2) → ℝ) (hT : 0 < colSq T) :
    (directionalK 0 a b (S,T) + directionalK 0 (-a) b (S,T))/2 =
      K n a (b * Real.sqrt (colSq T)) (colDot (lineUnit T) S ^ 2) (perp (lineUnit T) S) := by
  have hd : colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
    simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he (x : ℝ) : colSq (fitColumn S T x b) =
      (b * Real.sqrt (colSq T) + x * colDot (lineUnit T) S)^2 + x^2*perp (lineUnit T) S := by
    have ht := div_mul_cancel₀ (colDot S T) (Real.sqrt_pos.mpr hT).ne'
    rw [fitColumn_sq,perp,hd]
    linear_combination -b^2 * Real.sq_sqrt hT.le - 2*x*b * ht
  simp only [directionalK,he,K,Real.sqrt_sq_eq_abs,neg_sq,neg_mul,← sub_eq_add_neg]
  rcases le_total 0 (colDot (lineUnit T) S) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

end CLRT.Reserve
