module

public import CLRT.ReserveShellTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Tail bound for the moving interval in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.MovingReserve
open Conditional Reserve.Shell
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b c l L M η z Q D δ : ℝ}

private theorem tail_scale (hη : 0 < η) (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ 3*b →
      Real.exp ((η*b)^2/2 - (η*b)*η*b) *
        (M*a^2*Real.exp (η^2/64*a^2 + M*b)) ≤ δ*a^2/(1+b)^4 := by
  filter_upwards [exp_bound (H := 0) hδ M, eventually_gt_atTop 0,
    eventually_ge_atTop (4*(M+1)/η^2)] with b h hb hb'
  intro a ha hab
  have hj : (η*b)^2/2 - η*b*η*b + (η^2/64*a^2 + M*b) ≤ (0:ℝ)^2/2-b := by
    have hp := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hη)).mp hb') hb.le
    have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) (sq_nonneg η)
    linarith only [hp,hf,mul_nonneg (sq_nonneg η) (sq_nonneg b)]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg a))
  calc
    _ = M*Real.exp ((η*b)^2/2-η*b*η*b + (η^2/64*a^2+M*b))*(1+b)^4*a^2 :=
      by rw [Real.exp_add _ (η^2/64*a^2+M*b)]; ring
    _ ≤ _ := by gcongr

/-- `sec:angular`. For large enough truncation points the moving
interval loses at most an arbitrarily small part of the invariant gain. -/
theorem lower_inside (n : ℕ) (hη : 0 < η) (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ a b : ℝ, 0 < a → 0 ≤ b → a ≤ 3*b →
    ∀ u : Fin (n+2) → ℝ, colSq u = 1 → ∀ f : ℝ → ℝ,
      Integrable (fun T => f (Real.sqrt (colSq T))) (gaussian (b • u)) →
      (∀ t, t < L → f t = 0) →
      (∀ t ≥ L, (1-η)*b ≤ t → 0 < f t) →
      (∀ t ≥ L, -(M*a^2*Real.exp (η^2/64*a^2 + M*t)) ≤ f t) →
      -(δ*a^2/(1+b)^4) ≤ ∫ T, f (Real.sqrt (colSq T)) ∂gaussian (b • u) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (tail_scale hη hM hδ)
  filter_upwards [eventually_ge_atTop B] with L hL
  intro a b ha hb hab u hu f hi h₀ hp hq
  have hj : (1-η)*b ≤ b := by linarith only [mul_nonneg hη.le hb]
  rcases lt_or_ge b L with h|h
  · refine le_trans (neg_nonpos.mpr (by positivity)) (integral_nonneg fun T => ?_)
    rcases lt_or_ge (Real.sqrt (colSq T)) L with h'|h'
    · exact (h₀ _ h').ge
    · exact (hp _ h' (hj.trans (h.le.trans h'))).le
  let E := M*a^2*Real.exp (η^2/64*a^2 + M*b)
  have he : 0 ≤ E := by unfold E; positivity
  have hv : 0 < b := by linarith only [ha,hab]
  have ht := (mul_le_mul_of_nonneg_right (low_mass hu b η (mul_pos hη hv)) he).trans
    (hB b (hL.trans h) a ha hab)
  refine le_trans (neg_le_neg ht) ?_
  rw [← mul_neg, ← smul_eq_mul,← integral_indicator_const _ (low_measurable n b η)]
  refine integral_mono ((integrable_const _).indicator (low_measurable n b η)) hi fun T => ?_
  by_cases hl : T ∈ low n b η
  · rw [indicator_of_mem hl]
    rcases lt_or_ge (Real.sqrt (colSq T)) L with h'|h'
    · rw [h₀ _ h']
      exact neg_nonpos.mpr he
    refine le_trans (neg_le_neg ?_) (hq _ h')
    have hlt : Real.sqrt (colSq T) ≤ b := le_trans (le_of_lt hl) hj
    unfold E
    gcongr
  rw [indicator_of_notMem hl]
  rcases lt_or_ge (Real.sqrt (colSq T)) L with h'|h'
  · exact (h₀ _ h').ge
  exact (hp _ h' (le_of_not_gt hl)).le

end CLRT.MovingReserve
