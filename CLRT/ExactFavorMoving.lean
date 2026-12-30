module

public import CLRT.ExactFavorExponent
public import CLRT.SlopeReserveFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separately calibrated moving-slope rule in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open SlopeWindow Conditional
variable {x y d a b c C B r t z α H L E δ η ℓ l M R Q : ℝ} {n k : ℕ} {u : Fin (n+2) → ℝ}

open FirstOrder

/-- The printed ℓ²t² window from `sec:angular`, using the same slope
coefficient H as on [1,2]. For any fixed linear exponent Q and any
loss budget c in the cone, one test works simultaneously at all signals. -/
theorem moving (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hH : zStar hα ^ 2 < H) (hη : H < η) (hη' : η < 1)
    (hℓ : ℓ ∈ Ioo (0:ℝ) (1/4)) (hg : 3*ℓ*η < (1-η)^2/2)
    (Q : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∃ (ψ : Test Data) (M : ℝ), ψ.Binary ∧
      CondSimilar α (asTest ψ (n+2)) ∧ 0 < M ∧
      ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        let g := meanPower ψ a b u - meanPower (knownRule n hα) a b u
        (b ≤ L → 0 ≤ g) ∧ (a ≤ 3*b → -(c*a^2*exp (-(a^2)/2)/(1+b)^4) ≤ g) ∧
        (3*b ≤ a → M*a^2*exp (-(a^2)/2 + Q*a) ≤ g) := by
  have hp := ((sq_nonneg _).trans_lt hH).trans hη
  have hℓ' : ℓ ∈ Ico (0:ℝ) (1/4) := ⟨hℓ.1.le,hℓ.2⟩
  obtain ⟨E,δ,k,_,_,hk,he⟩ := SlopeWindow.bounds n hα hℓ' hH hη
  obtain ⟨K,hK,hm⟩ := moving_lower n hk
  have hl := shell_loss n ⟨hp,hη'⟩ ⟨hℓ.1.le,by linarith [hℓ.2]⟩ hg hc
    (limit (zStar hα) ℓ)
  filter_upwards [he,hl,eventually_ge_atTop (1:ℝ)] with L hL h₁ h₂
  obtain ⟨M,hM,h₃⟩ := shell_gain n hK hℓ h₂ Q
  obtain ⟨h,h₄⟩ := hL
  refine ⟨rule n hα h,M,rule_binary n hα h,rule_similar n hα h,hM,?_⟩
  intro a b ha hb u hu
  dsimp only
  obtain ⟨hi,hg'⟩ := SlopeWindow.power n hα h a b u hu
  rw [hg']
  refine ⟨?_,?_,?_⟩
  · intro hbl
    refine mul_nonneg (exp_pos _).le (integral_nonneg fun T => ?_)
    rcases lt_or_ge (√(colSq T)) L with ht|ht
    · exact (conditional_inactive _ _ _ _ _ _ ht).ge
    exact (h₄ _ ht a b ha hb
      (.inl ((mul_le_of_le_one_left hb hη'.le).trans (hbl.trans ht)))).1.le
  · intro hab
    have hv := h₁ ha hb hab h (fun _ ht hu => (h₄ _ ht a b ha hb (.inl hu)).1) u hu hi
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
  intro hab
  have hf := hm (z:=limit (zStar hα) ℓ) ha hb hℓ.1 h₂
    (fun _ ht => (h _ ht).cal.base) _ (fun _ ht => (h₄ _ ht a b ha hb (.inr hab)).2)
  have hv := h₃ _ _ ha hb hab u hu _ hf hi (fun t => by
    rcases lt_or_ge t L with ht|ht
    · exact (conditional_inactive _ _ _ _ _ _ ht).ge
    exact (h₄ t ht a b ha hb (.inr hab)).1.le)
  exact (le_of_eq (by rw [exp_add];ring)).trans (mul_le_mul_of_nonneg_left hv (exp_pos _).le)


end CLRT.ExactFavor
