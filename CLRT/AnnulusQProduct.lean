module

public import CLRT.AnnulusQProductEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining the three terms in the quadratic coefficient in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

variable {F H : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ}
  {G D : ℕ → (ℝ → ℝ) → ℝ → ℝ}

theorem UniformExpansion.add (h : UniformExpansion n J F G) (k : UniformExpansion n J H D) :
    UniformExpansion n J (fun f B l x => F f B l x + H f B l x)
      (fun j f x => G j f x + D j f x) := by
  intro f hf
  obtain ⟨C,hC,hc⟩ := h f hf
  obtain ⟨K,hK,hk⟩ := k f hf
  refine ⟨C+K,add_pos hC hK,?_⟩
  filter_upwards [hc,hk] with B h₁ h₂ x hx l hl
  simp only [mul_add,Finset.sum_add_distrib,add_sub_add_comm,add_mul]
  have hx' : 0 ≤ x := by linarith
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hx' _)).trans
  rw [add_mul]
  exact add_le_add (h₁ _ hx _ hl) (h₂ _ hx _ hl)

private theorem UniformExpansion.change (h : UniformExpansion n J F G)
    (hF : ∀ f, RegularProfile (n+1) f → ∀ B > 0, ∀ x > 0, ∀ l, H f B l x = F f B l x)
    (hG : ∀ f, RegularProfile (n+1) f → ∀ j x, D j f x = G j f x) :
    UniformExpansion n J H D := by
  intro f hf
  obtain ⟨C,hC,hc⟩ := h f hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_gt_atTop (0:ℝ)] with B h₁ hB x hx l hl
  simp only [hF f hf B hB x (by linarith),hG f hf]
  exact h₁ _ hx _ hl


/-- `sec:rapid`, F.3. The heat expansions and the calibrated multipliers
jointly give an Euler operator at leading order. At every positive order
the coefficient gains two powers of spatial decay per order. -/
theorem quadratic_series (n J : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hz : zStar hα = 1) (h₀ : HeatSeries n J 0) (h₁ : HeatSeries n J 1)
    (h₂ : HeatSeries n J 2) :
    ∃ G : ℕ → (ℝ → ℝ) → ℝ → ℝ, G 0 = L (n+1) ∧
      (∀ j, 0 < j → j ≤ J → ∀ f, RegularProfile (n+1) f →
        RegularProfile (n+1+2*j) (G j f)) ∧
      ∀ f, RegularProfile (n+1) f → ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop,
      ∀ x ≥ (1/2:ℝ), ∀ l ≥ 2*x,
        |quadraticCoeff (heat n (scaled f B l)) (B*x) (knownCritical n α ((B*x)^2)) -
          ∑ j ∈ range (J+1), (1/B^2)^j * G j f x| * x^(n+1) ≤
        C*(1/(B*x)^2)^(J+1) := by
  obtain ⟨hm₀,hm₁,hm₂⟩ := multiplier_series n J hα hz
  obtain ⟨A,ha,ha',ea⟩ := weighted_series hm₀ h₀
  obtain ⟨B,hb,hb',eb⟩ := weighted_series hm₁ h₁
  obtain ⟨C,hc,hc',ec⟩ := weighted_series hm₂ h₂
  let G (j : ℕ) := if j = 0 then L (n+1) else fun f x => A j f x + B j f x + C j f x
  refine ⟨G,by simp [G],?_,?_⟩
  · intro j hj _ f hf
    simp only [G,ite_eq_right hj.ne']
    exact ((ha j f hf).add (hb j f hf)).add (hc j f hf)
  let H := fun f B l x => quadraticCoeff (heat n (scaled f B l)) (B*x)
    (knownCritical n α ((B*x)^2))
  change UniformExpansion n J H G
  apply ((ea.add eb).add ec).change
  · intro f _ b hb x hx l
    unfold H
    rw [quadraticCoeff_group _ (mul_pos hb hx)]
    simp [heatScale,iteratedDeriv_succ]
  intro f hf j x
  by_cases hj : j = 0
  · subst j
    simp only [G,ite_true,(ha' f hf x).1 rfl,(hb' f hf x).2.1 rfl,(hc' f hf x).2.2 rfl,L]
    push_cast
    ring
  simp only [G,ite_eq_right hj]

end Critical
end CLRT.Annulus
