module

public import CLRT.FisherWeightedMass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

namespace Window

private theorem cutoff_shift (hb : b ≠ 0) (hq : b^2/4 ≤ q) (hc : 0 < c) (hc' : c ≤ C)
    (ht : 0 ≤ t) (hd : 0 ≤ d) :
    ABC.Y c q d ≤ c ∧ c - ABC.Y c q d ≤ (64*t+4*C)/b^2 * d := by
  have hb' := sq_pos_of_ne_zero hb
  have hq' : 0 < q := by linarith
  constructor
  · exact max_le hc.le (mul_le_of_le_one_right hc.le (sub_le_self _ (by positivity)))
  · have h : c/(q+c) ≤ (64*t+4*C)/b^2 := by
      rw [div_le_div_iff₀ (by positivity) hb']
      have h₁ : b^2 ≤ 4*(q+c) := by linarith
      linarith [mul_le_mul_of_nonneg_left h₁ hc.le,
        mul_le_mul_of_nonneg_right (show 4*c ≤ 64*t+4*C by linarith) (by positivity : 0 ≤ q+c)]
    refine (sub_le_sub_left (le_max_right _ _) _).trans ?_
    have h' := mul_le_mul_of_nonneg_right h hd
    rw [div_mul_eq_mul_div] at h'
    rw [mul_sub,mul_one,sub_sub_cancel,← mul_div_assoc]
    exact h'


def score (a c r : ℝ) (u T S : Fin k → ℝ) :=
  let v := lineUnit T
  blend r (a * colDot v u * colDot v S) (a * cross v u S) - cosh (a*colDot v u * √c)

private theorem perpendicular (a : ℝ) (v u S : Fin k → ℝ) (hv : colSq v = 1)
    (hp : perp v u ≤ 1/128) :
    |a * cross v u S| ≤ |a| * √(perp v u * perp v S) ∧
      (a * cross v u S)^2 ≤ a^2*perp v S/128 := by
  have ht := cross_sq v u S hv
  have hd := (perp_mem v S hv).1
  constructor
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt ht)
      (abs_nonneg a)
  · rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hp hd))
      (sq_nonneg a)).trans_eq ?_
    ring

theorem score_le (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : |r| ≤ 1) (u t S : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (ht : colSq t ≤ b^2/1024) :
    let T := b • u + t
    let v := lineUnit T
    let c := knownCritical n α (colSq T)
    let C := knownCritical n α 0
    let m := slope b C (colSq t) (perp v u) r
    change ψ (clrtLevel n hα).1 T S * score a c r u T S ≤
      strip a C m c ((colDot v S)^2,perp v S) := by
  intro T v c C m
  have hc : 0 < c := critical_positive n hα _
  have hC : 0 < C := critical_positive n hα _
  have hc' : c ≤ C := cutoff_upper (n+1) hα _
  have ht' : 0 ≤ colSq t := by unfold colSq; positivity
  obtain ⟨hq,hρ,hρ',hs,hs'⟩ := good_angle b hb u t hu ht
  have hT : 0 < colSq T := lt_of_lt_of_le (by positivity) hq
  have hv := lineUnit_unit T hT
  have hd := (perp_mem v S hv).1
  have hp := (perp_mem v u hv).1
  have hm : 0 ≤ m := slope_nonneg b r hC.le ht'
  have h₀ := ABC.data_sign n hα ψ (S,T)
  rw [(projected_stats T S).1,(projected_stats T S).2] at h₀
  have hA : |a|/2 ≤ |a*colDot v u| := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hρ (abs_nonneg a)]
  have hA' : |a*colDot v u| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hρ'
  obtain ⟨hY,hw⟩ := cutoff_shift hb hq hc hc' ht' hd
  obtain ⟨hδ,hδ'⟩ := perpendicular a v u S hv hs'
  obtain ⟨he,he'⟩ := slope_dominates hb hC.le ht' hd hp hs r
  rcases le_or_gt (change ψ (clrtLevel n hα).1 T S * score a c r u T S) 0 with h|h
  · exact h.trans (strip_nonneg a C c hm _ hd)
  obtain ⟨h₁,h₂⟩ := weighted_scalar ha hA hA' (mul_pow _ _ _) (sq_nonneg _) hd hc.le hc'
    hY (hw.trans he) (sqrt_nonneg _) hr hδ hδ' he' (change_abs _ _ _ _) h₀ h
  have hi : (colDot v S)^2 ∈ Icc (c-width a C m (perp v S)) (c+width a C m (perp v S)) := by
    change |(colDot v S)^2-c| ≤ width a C m (perp v S) at h₁
    exact ⟨by linarith [(abs_le.mp h₁).1],by linarith [(abs_le.mp h₁).2]⟩
  unfold strip
  dsimp only
  rw [ite_eq_left hi]
  exact h₂

end Window

end CLRT.Fisher

