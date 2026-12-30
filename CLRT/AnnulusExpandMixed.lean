module

public import CLRT.AnnulusExpandTaylor
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}


abbrev Plane := ℝ × ℝ
abbrev Axis := Plane × ℝ
/-- Expansion first in inverse scale, then in square root of angle. -/
def mixed (F : Axis → ℝ) (l j : ℕ) : ℝ → ℝ :=
  evenPart (evenPart F l) j

def unitBox : Set Plane := Icc (1/2:ℝ) 3 ×ˢ Icc (0:ℝ) (1/4)
def openBox : Set Plane := Ioo (1/3:ℝ) (7/2) ×ˢ Ioo (-1/2:ℝ) (1/2)

theorem box_open : IsOpen openBox := isOpen_Ioo.prod isOpen_Ioo
theorem box_compact : IsCompact unitBox := isCompact_Icc.prod isCompact_Icc

theorem box_sub_open : unitBox ⊆ openBox := by
  rintro p ⟨⟨hx,hx'⟩,⟨ht,ht'⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

variable {T : Set Axis} {G : Axis → ℝ}

theorem mixed_smooth (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G T)
    (hs : ∀ p ∈ openBox, (p,(0:ℝ)) ∈ T) (l j : ℕ) :
    ContDiffOn ℝ ∞ (mixed G l j) (Ioo (1/2:ℝ) 3) := by
  apply evenPart_smooth box_open (evenPart_smooth hT hG hs l)
  intro x hx
  exact box_sub_open ⟨Ioo_subset_Icc_self hx,by constructor <;> norm_num⟩

theorem mixed_tail (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G T)
    (hs : ∀ p ∈ openBox, (p,(0:ℝ)) ∈ T)
    (he : ∀ x h u : ℝ, G ((x,-h),u) = G ((x,h),u)) (l J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (1/2:ℝ) 3, ∀ t ∈ Icc (0:ℝ) (1/4),
      |evenPart G l (x,t) - evenPart G l (x,0) - ∑ i ∈ Finset.range J,
          (t^2)^(i+1) * mixed G l (i+1) x| ≤ C * (t^2)^(J+1) := by
  apply even_diff_uniform isCompact_Icc box_open (evenPart_smooth hT hG hs l) box_sub_open
  intro x _ t
  unfold evenPart
  exact congrArg (fun f => evenCoeff f l) (funext (he x t))

def contrast (G : Axis → ℝ) (x u t : ℝ) := G ((x,t),u) - G ((x,0),u)

theorem mixed_increment {r : ℝ} (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G T)
    (hs : ∀ p ∈ openBox, (p,(0:ℝ)) ∈ T) (hb : unitBox ×ˢ Icc 0 r ⊆ T)
    (hu : ∀ x t u : ℝ, G ((x,t),-u) = G ((x,t),u))
    (he : ∀ x h u : ℝ, G ((x,-h),u) = G ((x,h),u)) (hr : r ≤ 1)
    (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (1/2:ℝ) 3, ∀ t ∈ Icc (0:ℝ) (1/4),
      ∀ u ∈ Icc 0 r, |contrast G x u t - contrast G x 0 t -
        ∑ j ∈ Finset.range J, (t^2)^(j+1) * ∑ l ∈ Finset.range J,
          (u^2)^(l+1) * mixed G (l+1) (j+1) x| ≤
        C * ((u^2)^(J+1) + (t^2)^(J+1)) := by
  obtain ⟨A,hA,h⟩ := even_diff_uniform box_compact hT hG hb
    (fun p _ t => hu p.1 p.2 t) J
  choose K hK hk using fun l => mixed_tail hT hG hs he (l+1) J
  have hsum : 0 ≤ ∑ l ∈ Finset.range J, K l :=
    Finset.sum_nonneg (fun l _ => (hK l).le)
  refine ⟨2*A + ∑ l ∈ Finset.range J, K l,by positivity,?_⟩
  intro x hx t ht u hu'
  have h₁ := h (x,t) ⟨hx,ht⟩ u hu'
  have h₂ := h (x,0) ⟨hx,by constructor <;> norm_num⟩ u hu'
  let S (t : ℝ) := ∑ l ∈ Finset.range J, (u^2)^(l+1) * evenPart G (l+1) (x,t)
  have h₃ : |contrast G x u t - contrast G x 0 t - (S t-S 0)| ≤ 2*A * (u^2)^(J+1) := by
    rw [show contrast G x u t - contrast G x 0 t - (S t-S 0) =
        (G ((x,t),u)-G ((x,t),0)-S t) - (G ((x,0),u)-G ((x,0),0)-S 0) by
      unfold contrast; ring]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  let D (l : ℕ) := ∑ j ∈ Finset.range J, (t^2)^(j+1) * mixed G (l+1) (j+1) x
  have hd : ∑ j ∈ Finset.range J, (t^2)^(j+1) * ∑ l ∈ Finset.range J,
      (u^2)^(l+1) * mixed G (l+1) (j+1) x =
      ∑ l ∈ Finset.range J, (u^2)^(l+1) * D l := by
    simp only [Finset.mul_sum,D]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h₄ : |S t-S 0-∑ l ∈ Finset.range J, (u^2)^(l+1) * D l| ≤
      (∑ l ∈ Finset.range J, K l) * (t^2)^(J+1) := by
    unfold S
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (u^2)^(l+1))]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (hk l x hx t ht)
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hu'.1 (hu'.2.trans hr))
  rw [hd]
  apply (abs_sub_le _ (S t-S 0) _).trans
  apply (add_le_add h₃ h₄).trans
  nlinarith only [mul_nonneg hsum (pow_nonneg (sq_nonneg u) (J+1)),
    mul_nonneg hA.le (pow_nonneg (sq_nonneg t) (J+1))]

end Expansion
end CLRT.Annulus

