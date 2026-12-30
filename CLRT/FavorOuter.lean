module

public import CLRT.FavorOuterAxis
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gaussian integration for the directional test in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Favor
open Real

open Conditional Reserve.Shell Outer

variable {n : ℕ}

def outerGain (f : ℝ → ℝ → (Fin (n+2) → ℝ) → ℝ → ℝ)
    (a b : ℝ) (u : Fin (n+2) → ℝ) :=
  exp (-(a^2)/2) * (∫ T, f a b u (√(colSq T)) ∂gaussian (b • u))

/-- Integrate the directional change over the first-stage length.
The two global lower envelopes hold with the same constant as the
directional gain retains its dimension-specific order at the axis. -/
theorem outer (n : ℕ) {z c C L : ℝ} (hz : 0 < z) (hc : 0 < c)
    (hC : 0 < C) (hL : 2 ≤ L) (f : ℝ → ℝ → (Fin (n+2) → ℝ) → ℝ → ℝ)
    (hi : ∀ a b : ℝ, 0<a → 0≤b → ∀ u, colSq u=1 →
      Integrable (fun T => f a b u (√(colSq T))) (gaussian (b • u)))
    (h₀ : ∀ a b : ℝ, 0<a → 0≤b → ∀ u, colSq u=1 → ∀ t ∈ Ico (0:ℝ) L, f a b u t = 0)
    (h₁ : ∀ a b : ℝ, 0<a → 0≤b → ∀ u, colSq u=1 → ∀ t ≥ L,
      -(C*a^2*exp (C*a)) ≤ f a b u t)
    (h₂ : ∀ a b : ℝ, 0<a → 0≤b → ∀ u, colSq u=1 → ∀ t ≥ L,
      a ≤ 3*b → b/2 ≤ t → t ≤ 2*b →
        a*sinh (a*z)*(c*P n t (u 0)/t^2 - C/t^4) ≤ f a b u t) :
    ∃ K : ℝ, 0 < K ∧
      (∀ a b : ℝ, 0<a → 0≤b → ∀ u, colSq u=1 →
        let G := outerGain f a b u;
        -(K*a^2*exp (-(a^2)/2+K*a)) ≤ G ∧
        (a ≤ 3*b → -(K*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4) ≤ G)) ∧
      ∀ a : ℝ, 0 < a → ∃ k : ℝ, 0<k ∧ ∀ᶠ b : ℝ in atTop,
        k*axisRate n b/b^2 ≤ outerGain f a b (axis n) := by
  let K := max C (total n c C z)
  have hK : C ≤ K := le_max_left _ _
  have hK' : total n c C z ≤ K := le_max_right _ _
  refine ⟨K,hC.trans_le hK,?_,?_⟩
  · intro a b ha hb u hu G
    have he := hi a b ha hb u hu
    have hcos := cosh_pos (a*z)
    constructor
    · have hlo (t : ℝ) (ht : 0 ≤ t) : -(C*a^2*exp (C*a)) ≤ f a b u t := by
        rcases lt_or_ge t L with h|h
        · rw [h₀ a b ha hb u hu t ⟨ht,h⟩]
          exact neg_nonpos.mpr (by positivity)
        exact h₁ a b ha hb u hu t h
      have h := integral_mono (integrable_const _) he
        (fun T => hlo _ (sqrt_nonneg (colSq T)))
      rw [integral_const,probReal_univ,one_smul] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
      rw [exp_add,mul_neg,neg_le_neg_iff]
      refine le_trans ?_ (b:=C*a^2*(exp (-(a^2)/2)*exp (C*a))) ?_
      · exact le_of_eq (by ring)
      · gcongr
    intro hab
    have hD : Target a b c z L u 0 := ⟨by positivity,Or.inl rfl⟩
    have h := Outer.integrated hc hC hz hL ha hb hab hu he (h₀ a b ha hb u hu)
      (h₁ a b ha hb u hu) (fun t ht => h₂ a b ha hb u hu t ht hab) hD
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [zero_sub,mul_neg,neg_le_neg_iff]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hK' (shape_pos ha hb z).le) (exp_pos _).le) ?_
    exact le_of_eq (by unfold shape; ring)
  intro a ha
  let D := a*sinh (a*z)*c/40
  have hD : 0 < D := by
    have hs := sinh_pos_iff.mpr (show 0 < a*z by positivity)
    unfold D; positivity
  refine ⟨exp (-(a^2)/2)*(D/2),by positivity,?_⟩
  filter_upwards [axis_target n hc hz ha L,axis_absorb n hD a z (total n c C z),
    eventually_ge_atTop a] with b htarget habs hb
  have hb' := ha.le.trans hb
  have hab : a ≤ 3*b := by linarith
  have hu := axis_unit n
  have h := Outer.integrated hc hC hz hL ha hb' hab hu (hi a b ha hb' _ hu)
    (h₀ a b ha hb' _ hu) (h₁ a b ha hb' _ hu)
    (fun t ht => h₂ a b ha hb' _ hu t ht hab) htarget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (habs.trans h) (exp_pos _).le)
  exact le_of_eq (by ring)

end CLRT.Favor
