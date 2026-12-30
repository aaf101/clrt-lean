module

public import CLRT.FisherGeometry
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

/-- Width of the strip of possible paired gain in `sec:fisher`. -/
def width (a b C t d : ℝ) :=
  ((64*t+4*C)/b^2 * d)*cap a C d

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

private theorem cross_angle (a b : ℝ) (hb : b ≠ 0)
    (u v S : Fin k → ℝ) (hv : colSq v = 1) (hc : 0 ≤ C)
    (hs : b^2*perp v u ≤ 8*t) (hs' : perp v u ≤ 1/128) :
    (a*cross v u S)^2 ≤ a^2 * perp v S/128 ∧
    (a*cross v u S)^2 ≤ a^2 * ((64*t+4*C)/b^2 * perp v S/8) := by
  have hd := (perp_mem v S hv).1
  have h := cross_sq v u S hv
  rw [mul_pow]
  constructor
  · refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hs' hd))
      (sq_nonneg a)).trans_eq ?_
    ring
  · have hu : perp v u ≤ ((64*t+4*C)/b^2) / 8 := by
      rw [div_right_comm,le_div_iff₀ (sq_pos_of_ne_zero hb)]
      linarith
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hu hd))
      (sq_nonneg a)).trans_eq ?_
    ring

/-- Height times the indicator of a short interval. The angle bound
provides the first factor, and integrating the indicator provides the second. -/
def strip (a b C t c : ℝ) (p : ℝ × ℝ) :=
  if p.1 ∈ Icc (c-width a b C t p.2) c then a^2 * width a b C t p.2 else 0

theorem strip_nonneg (a b c : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (y : ℝ) (hd : 0 ≤ d) :
    0 ≤ strip a b C t c (y,d) := by
  unfold strip width cap
  dsimp only
  split <;> positivity

/-- Conditional loss estimate for arbitrary tests under a reflection of
the first column in the second, as used for `sec:fisher` with constant weights. -/
theorem local_pair (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (ha : a ≠ 0) (hb : b ≠ 0) (u t S : Fin (n+2) → ℝ)
    (hu : colSq u = 1) (ht : colSq t ≤ b^2/1024) :
    let T := b • u + t
    let v := lineUnit T
    let c := knownCritical n α (colSq T)
    (ψ.reject (S,T) - (clrtLevel n hα).1.reject (S,T)) *
      centered (a*colDot v u) c ((colDot v S)^2) (a*cross v u S) ≤
    strip a b (knownCritical n α 0) (colSq t) c ((colDot v S)^2,perp v S) := by
  intro T v c
  have hc : 0 < c := critical_positive n hα _
  have hC : 0 < knownCritical n α 0 := critical_positive n hα _
  have hc' : c ≤ knownCritical n α 0 := cutoff_upper (n+1) hα _
  have ht' : 0 ≤ colSq t := by unfold colSq; positivity
  obtain ⟨hq,hρ,hρ',hs,hs'⟩ := good_angle b hb u t hu ht
  have hT : 0 < colSq T := lt_of_lt_of_le (by positivity) hq
  have hv := lineUnit_unit T hT
  have hd := (perp_mem v S hv).1
  have hh : |ψ.reject (S,T) - (clrtLevel n hα).1.reject (S,T)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := ψ.bounds (S,T)
    obtain ⟨h₃,h₄⟩ := (clrtLevel n hα).1.bounds (S,T)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₀ := ABC.data_sign n hα ψ (S,T)
  rw [(projected_stats T S).1,(projected_stats T S).2] at h₀
  have hA : |a|/2 ≤ |a*colDot v u| := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hρ (abs_nonneg a)]
  have hA' : |a*colDot v u| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hρ'
  obtain ⟨hY,hw⟩ := cutoff_shift hb hq hc hc' ht' hd
  obtain ⟨hδ,hδ'⟩ := cross_angle a b hb u v S hv hC.le hs hs'
  rcases le_or_gt ((ψ.reject (S,T) - (clrtLevel n hα).1.reject (S,T)) *
      centered (a*colDot v u) c ((colDot v S)^2) (a*cross v u S)) 0 with hp|hp
  · exact hp.trans (strip_nonneg a b c hC.le ht' _ hd)
  obtain ⟨hy,he,hb'⟩ := paired_scalar ha hA hA' (sq_nonneg _) hd hc' hY hw hδ hδ' hh h₀ hp
  have hm : (colDot v S)^2 ∈ Icc (c-width a b (knownCritical n α 0) (colSq t) (perp v S)) c :=
    ⟨sub_le_comm.mp he,hy⟩
  unfold strip
  dsimp only
  rw [ite_eq_left hm]
  exact hb'

end CLRT.Fisher

