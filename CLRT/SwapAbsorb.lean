module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace CLRT.Swap

private theorem choose_rate {θ : ℝ} (hθ : 1/4 < θ) :
    ∃ ρ ∈ Ioo (0:ℝ) (1/2), (1-ρ)/2 < 2*θ/(1+2*(2*θ)) := by
  have hp : 0 < 1+2*(2*θ) := by linarith
  have h₁ : 1/4 < 2*θ/(1+2*(2*θ)) := by rw [lt_div_iff₀ hp]; linarith
  have h₂ : 2*θ/(1+2*(2*θ)) < 1/2 := by rw [div_lt_iff₀ hp]; linarith
  obtain ⟨ρ,hr,hr'⟩ := exists_between
    (show 1-2*(2*θ/(1+2*(2*θ))) < 1/2 by linarith only [h₁])
  exact ⟨ρ,⟨by linarith only [hr,h₂],hr'⟩,by linarith only [hr]⟩

private theorem penalty {ρ L r : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hr : (1-ρ)/2 < r)
    (a b : ℝ) :
    -a^2/2 + L*|a| + -r*b^2 ≤ L^2/ρ + -(1-ρ)*(a^2+b^2)/2 := by
  have ha : L*|a| - ρ*a^2/2 ≤ L^2/ρ := by
    rw [le_div_iff₀ hρ]
    have h := sq_nonneg (ρ*|a| - L)
    rw [sub_sq,mul_pow,sq_abs] at h
    linarith only [h,sq_pos_of_pos hL]
  linarith only [ha,mul_le_mul_of_nonneg_right hr.le (sq_nonneg b)]

private theorem small_weight {A δ η : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε ∈ Ioc (0:ℝ) η, A * ε^2 ≤ δ/2 := by
  let x := Real.sqrt ((δ/2)/A)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨min η x,⟨lt_min hη hx,min_le_left _ _⟩,?_⟩
  rw [← le_div_iff₀' hA]
  have he : x^2 = (δ/2)/A := Real.sq_sqrt (by positivity)
  exact ((sq_le_sq₀ (lt_min hη hx).le hx.le).mpr (min_le_right _ _)).trans_eq he

/-- `sec:logproof`. For any exchange rate θ above one quarter,
choose the tilt before the positive gain coefficient is known. Then a
single exchange width, below any prescribed cap, keeps the possible
loss below half the improvement for every pair of signals. -/
theorem absorb {K L θ : ℝ} (hK : 0 < K) (hL : 0 < L) (hθ : 1/4 < θ) :
    ∃ ρ ∈ Ioo (0:ℝ) (1/2), ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      ∃ ε ∈ Ioc (0:ℝ) η, ∀ a b : ℝ,
        K*ε^2*a^2 * Real.exp (-a^2/2 + L*|a|) * Real.exp (-(2*θ/(1+2*(2*θ)))*b^2) ≤
          (δ/2)*a^2 * Real.exp (-(1-ρ)*(a^2+b^2)/2) := by
  obtain ⟨ρ,hρ,hr⟩ := choose_rate hθ
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ η hη
  obtain ⟨ε,hε,hw⟩ := small_weight (mul_pos hK (Real.exp_pos (L^2/ρ))) hδ hη
  refine ⟨ε,hε,?_⟩
  intro a b
  rw [mul_assoc (K*ε^2*a^2),← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (penalty hρ.1 hL hr a b))
    (by positivity)).trans ?_
  rw [Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg a)]

end CLRT.Swap
