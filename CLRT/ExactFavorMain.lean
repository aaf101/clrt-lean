module

public import CLRT.ExactFavorAverage
public import CLRT.FavorMainRate
import all CLRT.FavorCore
import all CLRT.FavorMainRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The main contribution of the printed field in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

variable {p q A : ℝ}


private theorem exact_core_step (ht : 2 ≤ t) (hu : colSq u = 1)
    (hcap : CapControl u t B γ c C)
    (hk : ∀ x ∈ Icc (-1:ℝ) 1,
      let K := primitive n a B d (√(threshold n α t d)) x
      0 ≤ K ∧ K ≤ q*exp (-γ*B*(1-x)) ∧ (B*(1-x) ≤ 1 → p ≤ K)) :
    t*p * (∫ v, capProfile t B u v ∂directions (n+2)) -
      ((2*(n:ℝ)+32)/t*q) * (∫ v, weight B γ u v ∂directions (n+2)) ≤
        2 * exact_angularCore n α t a B u d := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hcap.active.const_mul _) (hcap.base.const_mul _)]
  unfold exact_angularCore
  rw [← integral_const_mul]
  refine integral_mono_ae ((hcap.active.const_mul _).sub (hcap.base.const_mul _))
    ((exact_angular_int ht hu α a B d).const_mul _) ?_
  filter_upwards [directions_unit (0:Fin (n+2))] with v hv
  obtain ⟨hk₁,hk₂,hk₃⟩ := hk _ (dot_mem hv hu)
  simp only [capProfile,weight,mul_assoc ((2*(n:ℝ)+32)/t)]
  rw [← mul_assoc 2]
  exact Favor.scalar_core (P_mem n ht (first_mem hv)).1.le (by linarith : 0 < t)
    (profile_div n ht (first_mem hv)) (by positivity) hk₁ hk₂ hk₃


theorem exact_core_bound (ht : 2 ≤ t) (hu : colSq u = 1) (hcap : CapControl u t B γ c C)
    (hp : 0 < p) (hq : 0 < q) (hA : 0 ≤ A)
    (hk : ∀ x ∈ Icc (-1:ℝ) 1,
      let K := primitive n a B d (√(threshold n α t d)) x
      0 ≤ K ∧ K ≤ q*(A*exp B)*exp (-γ*B*(1-x)) ∧ (B*(1-x) ≤ 1 → p*(A*exp B) ≤ K)) :
    A * radialWeight n B * (t*(p*c)*P n t (u 0) - ((2*(n:ℝ)+32)*q*C)/t) ≤
      2 * exact_angularCore n α t a B u d := by
  have ht' : 0 < t := by linarith
  refine le_trans ?_ (exact_core_step ht hu hcap hk)
  have he := mul_le_mul_of_nonneg_left hcap.center (show 0 ≤ t*p*A by positivity)
  have hf := mul_le_mul_of_nonneg_left hcap.tail
    (show 0 ≤ (2*(n:ℝ)+32)/t*q*A by positivity)
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [he,hf]

private theorem exact_core_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ,
      0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ d ∈ Icc (1:ℝ) 2, let B := b*t
      (a*sinh (a*zStar hα)/B) * radialWeight n B * (t*c*P n t (u 0) - C/t) ≤
        exact_angularCore n α t a B u d := by
  have hz := (zStar_spec hα).1
  obtain ⟨D,hD,hd⟩ := radius_close n hα
  obtain ⟨p,q,γ,L,hp,hq,hγ,_,hk⟩ := primitive_bounds n hz hD
  obtain ⟨c,C,hc,hC,hcap⟩ := cap_bounds n hγ
  refine ⟨p*c/2,(2*(n:ℝ)+32)*q*C/2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop L,hcap] with t ht hl h
  intro a b ha hab h₁ h₂ u hu d hm B
  obtain ⟨hi,_,hj,hf,_,hg⟩ := h b h₁ h₂ u hu
  have he : CapControl u t B γ c C := ⟨hi,hj,hf,hg⟩
  have ht' : 0 < t := by linarith
  have hb : 1 ≤ b := by linarith
  have hb' := zero_lt_one.trans_le hb
  have hB : L ≤ B := hl.trans (le_mul_of_one_le_left ht'.le hb)
  have hA : a^2 ≤ 18*B := by
    unfold B
    nlinarith [mul_le_mul_of_nonneg_left h₁ hb'.le]
  have hs := sinh_pos_iff.mpr (mul_pos ha hz)
  have hh := exact_core_bound (a:=a) (α:=α) (d:=d) ht hu he hp hq
    (show 0 ≤ a*sinh (a*zStar hα)/B by unfold B; positivity)
  have hr : ∀ x ∈ Icc (-1:ℝ) 1,
      let K := primitive n a B d (√(threshold n α t d)) x
      let A := a*sinh (a*zStar hα)/B
      0 ≤ K ∧ K ≤ q*(A*exp B)*exp (-γ*B*(1-x)) ∧ (B*(1-x) ≤ 1 → p*(A*exp B) ≤ K) := by
    intro x hx
    have hr := hd t b ht hb' h₁ d hm
    simpa only [div_mul_eq_mul_div] using hk a B d _ x ha hB hA hm hr hx
  specialize hh hr
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]
/-- `sec:angular`. The first-order term produces the preferred-direction
gain, with a loss proportional to t⁻⁴ independent of the direction. -/
theorem exact_main_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ,
      0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ ε : ℝ, 0 ≤ ε → let B := b*t
      ε * (a*sinh (a*zStar hα)) * radialWeight n B * (c*P n t (u 0)/t^2 - C/t^4) ≤
        ∫ v, mainTerm n α (G n) ε t a v u * exp (B * colDot v u) ∂directions (n+2) := by
  obtain ⟨c,C,hc,hC,hg⟩ := exact_core_rate n hα
  let I := Icc (1:ℝ) 2
  let μ := (chiSqLaw (n+1)).restrict I
  let m := (chiSqLaw (n+1)).real I
  have hm : 0 < m := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((chiSqLaw_interval n zero_le_one (show (1:ℝ)<2 by norm_num)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne'
  refine ⟨m*c/2,2*m*C,by positivity,by positivity,?_⟩
  filter_upwards [hg,eventually_ge_atTop (2:ℝ)] with t h ht
  intro a b ha hab h₁ h₂ u hu ε he B
  have ht' : 0 < t := by linarith
  have hA := mul_pos ha (sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1))
  obtain ⟨_,hi,hf⟩ := exact_main_average ht hu α ε a B
  have hl := integral_mono_ae (integrable_const (μ := μ) _) hi
    ((ae_restrict_mem measurableSet_Icc).mono (fun d hd => h a b ha hab h₁ h₂ u hu d hd))
  rw [setIntegral_const,smul_eq_mul] at hl
  rw [hf]
  exact (Favor.compare_scale hm (P_mem n ht (first_mem hu)).1.le hA (radialWeight_pos n B)
    hc hC ht' h₁ h₂ he).trans (mul_le_mul_of_nonneg_left hl (by positivity))

end CLRT.ExactFavor
