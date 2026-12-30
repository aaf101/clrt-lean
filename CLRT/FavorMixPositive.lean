module

public import CLRT.FavorMixRule
public import CLRT.Reserve
public import CLRT.MovingReserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise positivity of the three-way mixture in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Favor
open Real FirstOrder Rates

variable {n : ℕ} {α ζ a b K c C I H D z : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem inside (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hζ : 0 < ζ) (hk : ζ*K < c/4)
    (hI : c*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4 ≤ I)
    (hH : -(c/2*a^2*exp (-(a^2)/2)/(1+b)^4) ≤ H)
    (hD : -(K*a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4) ≤ D) :
    0 < I+H ∧ 0 < I+H+ζ*D := by
  let W := a^2*exp (-(a^2)/2)*cosh (a*z)/(1+b)^4
  have hp : 0 < W := by unfold W; have := cosh_pos (a*z); positivity
  have hu : c*W ≤ I := by apply le_trans _ hI; exact le_of_eq (by unfold W; ring)
  have hv : -(c/2*W) ≤ H := by
    apply le_trans _ hH
    apply neg_le_neg
    unfold W
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_cosh _)) (by positivity)
  have hw : -(K*W) ≤ D := by apply le_trans _ hD; exact le_of_eq (by unfold W; ring)
  constructor <;> linarith only [hu,hv,mul_le_mul_of_nonneg_left hw hζ.le,
    mul_lt_mul_of_pos_right hk hp,mul_pos hc hp]


private theorem outside (ha : 0 < a) (hc : 0 < C) (hζ : 0 < ζ) (hk : ζ*K < C/2)
    (hI : 0 < I) (hH : C*a^2*exp (-(a^2)/2+K*a) ≤ H)
    (hD : -(K*a^2*exp (-(a^2)/2+K*a)) ≤ D) :
    0 < I+H ∧ 0 < I+H+ζ*D := by
  have hp : 0 < a^2*exp (-(a^2)/2+K*a) := by positivity
  constructor <;> linarith only [hI,hH,mul_le_mul_of_nonneg_left hD hζ.le,
    mul_lt_mul_of_pos_right hk hp,mul_pos hc hp]

private theorem choose_weight (hc : 0 < c) (hC : 0 < C) (hK : 0 < K) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ*K < c/4 ∧ ζ*K < C/2 := by
  let d := min (c/4) (C/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d/2/K,by positivity,?_⟩
  rw [div_mul_cancel₀ _ hK.ne']
  exact ⟨lt_of_lt_of_le (half_lt_self hd) (min_le_left _ _),
    lt_of_lt_of_le (half_lt_self hd) (min_le_right _ _)⟩


/-- `sec:angular`. Choose the power reserves and weight once, uniformly
over all non-null means and directions. The invariant part by itself
also gives a strictly positive gain. -/
theorem reserves {ρ : Test (Columns (n+2))} (ht : alphaZero < α)
    (h : Directional n hα ρ K) :
    ∃ (ψ χ : Test Data) (ζ : ℝ), CondSimilar α (asTest ψ (n+2)) ∧
      CondSimilar α (asTest χ (n+2)) ∧ 0 < ζ ∧ ∀ a b : ℝ, a ≠ 0 →
        ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        let μ := columnsLaw (a • u) (b • u)
        let φ := (clrtLevel n hα).1
        let i := gain μ (asTest ψ (n+2)) φ
        let m := gain μ (asTest χ (n+2)) φ
        0 < i+m ∧ 0 < i+m+ζ*gain μ ρ φ := by
  obtain ⟨ψ,_,hψ,hpos,c,hc,hi⟩ := Reserve.invariant_lower n hα ht
  obtain ⟨_,χ,C,_,hχ,_,hC,hm⟩ := (MovingReserve.invariant_lower n hα ht
    h.positive (show 0 < c/2 by positivity)).exists
  obtain ⟨ζ,hζ,hk,hk'⟩ := choose_weight hc hC h.positive
  refine ⟨ψ,χ,ζ,hψ,hχ,hζ,?_⟩
  intro a b ha u hu
  have h₀ := abs_pos.mpr ha
  have h₁ := abs_nonneg b
  have h₂ : 0 < meanPower ψ |a| |b| u - meanPower (knownRule n hα) |a| |b| u :=
    sub_pos.mpr (hpos _ _ u hu h₀.ne')
  obtain ⟨h₃,h₄⟩ := hm _ _ h₀ h₁ u hu
  obtain ⟨h₅,h₆⟩ := h.lower _ _ h₀ h₁ u hu
  let φ := (clrtLevel n hα).1
  have he :
      let i := meanPower ψ |a| |b| u - meanPower (knownRule n hα) |a| |b| u
      let m := meanPower χ |a| |b| u - meanPower (knownRule n hα) |a| |b| u
      0 < i+m ∧ 0 < i+m+ζ*gain (columnsLaw (|a| • u) (|b| • u)) ρ φ := by
    rcases le_total |a| (3*|b|) with hab|hab
    · exact inside h₀ h₁ hc hζ hk (hi _ _ h₀.le h₁ hab u hu) (h₃ hab) (h₆ hab)
    · exact outside h₀ hC hζ hk' h₂ (h₄ hab) h₅
  have hφ : (∫ p, φ.reject p ∂columnsLaw (|a| • u) (|b| • u)) =
      ∫ p, φ.reject p ∂columnsLaw (a • u) (b • u) :=
    meanPower_abs (knownRule n hα) a b hu
  simp only [meanPower_abs _ a b hu,gain,even_power ρ h.evenS h.evenT u a b,hφ] at he
  exact he

end CLRT.Favor
