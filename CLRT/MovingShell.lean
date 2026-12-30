module

public import CLRT.MovingShellTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Complementary gain from the moving interval in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.MovingReserve
open Conditional Reserve.Shell
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b c l L M η z Q D δ : ℝ}

private theorem lower_outside (hu : colSq u = 1) (ha : 0 < a) (hb : 0 ≤ b) (hab : 3*b ≤ a)
    (hQ : 0 < Q) (hD : 20*(Q+2) ≤ D) (hc : 0 < c) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hi : Integrable (fun T => f (Real.sqrt (colSq T))) (gaussian (b • u)))
    (h₀ : ∀ t, t < L → f t = 0) (hp : ∀ t ≥ L, 0 < f t)
    (hq : ∀ t ≥ L, b ≤ t → c*a^2*Real.exp ((9/10)*D*a-(2*D+4)*t) ≤ f t) :
    (mass n L * c * Real.exp (-(2*D+4)*(L+3))) * a^2 * Real.exp (Q*a) ≤
      ∫ T, f (Real.sqrt (colSq T)) ∂gaussian (b • u) := by
  let E := c * a^2 * Real.exp (-(2*D+4)*(L+3) + Q*a)
  have he : 0 ≤ E := by unfold E; positivity
  have hd : 0 < D := by linarith
  calc
    _ = mass n L * E := by unfold E; rw [Real.exp_add]; ring
    _ ≤ (gaussian (b • u)).real (region n b L) * E :=
      mul_le_mul_of_nonneg_right (mass_le hu hb hL) he
    _ ≤ _ := by
      rw [← smul_eq_mul, ← integral_indicator_const _ (region_measurable n b L)]
      refine integral_mono ((integrable_const _).indicator (region_measurable n b L)) hi fun T => ?_
      by_cases h : T ∈ region n b L
      · rw [indicator_of_mem h]
        change Real.sqrt (colSq T) ∈ Icc (b+L) (b+L+3) at h
        refine le_trans ?_ (hq _ ((le_add_of_nonneg_left hb).trans h.1)
          ((le_add_of_nonneg_right hL).trans h.1))
        unfold E
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 2*D+4 by positivity),
          mul_le_mul_of_nonneg_right hD ha.le,
          mul_le_mul_of_nonneg_left hab (show 0 ≤ 2*D+4 by positivity),ha,mul_pos hd ha]
      rw [indicator_of_notMem h]
      rcases lt_or_ge (Real.sqrt (colSq T)) L with h'|h'
      · exact (h₀ _ h').ge
      exact (hp _ h').le

/-- `sec:angular`. For every desired linear exponent, one truncation
works on the whole complement of the cone and limits losses inside it. -/
theorem shell (n : ℕ) {η Q D c M δ : ℝ} (hη : η ∈ Ioc (0:ℝ) (1/2))
    (hQ : 0 < Q) (hD : 20*(Q+2) ≤ D) (hc : 0 < c) (hM : 0 < M) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ → ℝ → ℝ → ℝ,
    (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      Integrable (fun T => f a b (Real.sqrt (colSq T))) (gaussian (b • u))) →
    (∀ a b t, t < L → f a b t = 0) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → ((1-η)*b ≤ t ∨ 3*b ≤ a) → 0 < f a b t) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → b ≤ t → 3*b ≤ a →
      c*a^2*Real.exp ((9/10)*D*a-(2*D+4)*t) ≤ f a b t) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b →
      -(M*a^2*Real.exp (η^2/64*a^2 + M*t)) ≤ f a b t) →
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 ≤ b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let g := ∫ T, f a b (Real.sqrt (colSq T)) ∂gaussian (b • u)
      (a ≤ 3*b → -(δ*a^2/(1+b)^4) ≤ g) ∧ (3*b ≤ a → C*a^2*Real.exp (Q*a) ≤ g) := by
  filter_upwards [lower_inside n hη.1 hM hδ,eventually_ge_atTop (0:ℝ)] with L hl hL
  intro f hi h₀ hp hq hr
  refine ⟨_,mul_pos (mul_pos (mass_pos n L) hc) (Real.exp_pos (-(2*D+4)*(L+3))),?_⟩
  intro a b ha hb u hu g
  constructor
  · intro hab
    exact hl a b ha hb hab u hu _ (hi a b u hu) (h₀ a b)
      (fun t ht h => hp t ht a b ha hb (.inl h)) (fun t ht => hr t ht a b ha hb)
  · intro hab
    exact lower_outside hu ha hb hab hQ hD hc hL (hi a b u hu) (h₀ a b)
      (fun t ht => hp t ht a b ha hb (.inr hab)) (fun t ht h => hq t ht a b ha hb h hab)

end CLRT.MovingReserve
