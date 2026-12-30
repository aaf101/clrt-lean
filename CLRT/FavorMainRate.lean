module

public import CLRT.FavorCore
public import CLRT.FavorPrimitiveBounds
public import CLRT.FavorCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Integrate the leading directional gain on shells with comparable radii. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}

private theorem core_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ,
      0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ d ∈ Icc (1:ℝ) 2, let B := b*t
      (a*sinh (a*zStar hα)/B) * radialWeight n B * (t*c*P n t (u 0) - C/t) ≤
        angularCore n α t a B u d := by
  have hz := (zStar_spec hα).1
  obtain ⟨D,hD,hd⟩ := radius_close n hα
  obtain ⟨p,q,γ,L,hp,hq,hγ,_,hk⟩ := primitive_bounds n hz hD
  obtain ⟨c,C,hc,hC,hcap⟩ := cap_bounds n hγ
  refine ⟨p*c,((n:ℝ)+5)*q*C,by positivity,by positivity,?_⟩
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
  refine core_bound ht hu he hp hq (by unfold B; positivity) ?_
  intro x hx
  have hr := hd t b ht hb' h₁ d hm
  simpa only [div_mul_eq_mul_div] using hk a B d _ x ha hB hA hm hr hx

private theorem compare_scale {m p A J : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (hA : 0 < A) (hJ : 0 < J) (hc : 0 < c) (hC : 0 < C) (ht : 0 < t)
    (h₁ : b/2 ≤ t) (h₂ : t ≤ 2*b) (he : 0 ≤ ε) :
    ε*A*J*((m*c/2)*p/t^2 - (2*m*C)/t^4) ≤
      ε/t*(m*(A/(b*t)*J*(t*c*p-C/t))) := by
  have hb : 0 < b := by linarith
  have hj : (m*c/2)*p/t^2 ≤ m*c*p/(b*t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ m*c*p*t by positivity)]
  have hk : m*C/((b*t)*t^2) ≤ 2*m*C/t^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ m*C*t^3 by positivity)]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hj hk)
    (show 0 ≤ ε*A*J by positivity)).trans_eq ?_
  field_simp

/-- `sec:angular`. The first-order term produces the preferred-direction
gain, with a loss proportional to t⁻⁴ independent of the direction. -/
theorem main_rate (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ,
      0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      ∀ ε : ℝ, 0 ≤ ε → let B := b*t
      ε * (a*sinh (a*zStar hα)) * radialWeight n B * (c*P n t (u 0)/t^2 - C/t^4) ≤
        ∫ v, mainTerm n α (g n) ε t a v u * exp (B * colDot v u) ∂directions (n+2) := by
  obtain ⟨c,C,hc,hC,hg⟩ := core_rate n hα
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
  obtain ⟨_,hi,hf⟩ := main_average ht hu α ε a B
  have hl := integral_mono_ae (integrable_const (μ := μ) _) hi
    ((ae_restrict_mem measurableSet_Icc).mono (fun d hd => h a b ha hab h₁ h₂ u hu d hd))
  rw [setIntegral_const,smul_eq_mul] at hl
  rw [hf]
  exact (compare_scale hm (P_mem n ht (first_mem hu)).1.le hA (radialWeight_pos n B)
    hc hC ht' h₁ h₂ he).trans (mul_le_mul_of_nonneg_left hl (by positivity))

end CLRT.Favor
