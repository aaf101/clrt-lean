module

public import CLRT.ReserveShellTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace CLRT.Reserve
open Conditional Shell

/-- `eq:reserve`. The gain is positive everywhere off the null. On the
cone a ≤ 3b the same comparison also gives a uniform quantitative bound. -/
theorem shell (n : ℕ) {η z c M : ℝ} (hη : η ∈ Ioc (0:ℝ) (1/2))
    (hz : 0 < z) (hc : 0 < c) (hM : 0 < M) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ f : ℝ → ℝ → ℝ → ℝ,
    (∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      Integrable (fun T => f a b (Real.sqrt (colSq T))) (gaussian (b • u))) →
    (∀ a b t, t < L → f a b t = 0) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → ((1-η)*b ≤ t ∨ 3*b ≤ a) → 0 < f a b t) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → b ≤ t → a ≤ 3*b →
      c*a^2*Real.cosh (a*z)/(t^2*(1+b*t)) ≤ f a b t) →
    (∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → -(M*a^2*Real.exp (M*a)) ≤ f a b t) →
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 < a → 0 ≤ b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      let g := ∫ T, f a b (Real.sqrt (colSq T)) ∂gaussian (b • u)
      0 < g ∧ (a ≤ 3*b → C*a^2*Real.cosh (a*z)/(1+b)^4 ≤ g) := by
  let D := mass n 0 * factor c 0 / 2
  have hD : 0 < D := half_pos (mul_pos (mass_pos n 0) (factor_pos hc le_rfl))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (absorb n hη.1 hM hD z)
  refine ⟨max z B,?_⟩
  intro L hL f hi h₁ h₂ h₃ h₄
  have hp := hz.trans_le ((le_max_left _ _).trans hL)
  let C := min D (mass n L * factor c L)
  have hC : 0 < C := lt_min hD (mul_pos (mass_pos n L) (factor_pos hc hp.le))
  refine ⟨C,hC,?_⟩
  intro a b ha hb u hu g
  by_cases h : a ≤ 3*b
  · have hk : C * shape a b z ≤ g := by
      have hx := fun t ht h' => h₂ t ht a b ha hb (Or.inl h')
      have hy := fun t ht h' => h₃ t ht a b ha hb h' h
      rcases le_total L b with hl|hl
      · have he := hB b (((le_max_right _ _).trans hL).trans hl) a ha h u hu
        have hr := integrated hu ha hb hc (l := 0) le_rfl (by simpa using hl) hp
          (E := M*a^2*Real.exp (M*a)) (by positivity) (hi a b u hu) (h₁ a b) hx hy
          (fun t ht _ => h₄ t ht a b ha hb)
        refine (mul_le_mul_of_nonneg_right (min_le_left D _) (shape_pos ha hb z).le).trans ?_
        unfold D at he ⊢
        unfold g
        linarith only [he,hr]
      · have hr := integrated hu ha hb hc hp.le (le_add_of_nonneg_left hb) hp
          (E := 0) le_rfl (hi a b u hu) (h₁ a b) hx hy (by
            intro t ht ht'
            linarith only [mul_nonneg hη.1.le hb,hl,ht,ht'])
        rw [mul_zero,sub_zero,← mul_assoc] at hr
        exact (mul_le_mul_of_nonneg_right (min_le_right D _) (shape_pos ha hb z).le).trans hr
    refine ⟨(mul_pos hC (shape_pos ha hb z)).trans_le hk,fun _ => ?_⟩
    simpa only [shape,← mul_div_assoc,← mul_assoc] using hk
  · exact ⟨outside hu hb hp (hi a b u hu) (h₁ a b)
      (fun t ht => h₂ t ht a b ha hb (Or.inr (le_of_not_ge h))),fun h' => (h h').elim⟩

end CLRT.Reserve
