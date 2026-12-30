module

public import CLRT.ABCLossSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small-angle bounds for the two phases in `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

private theorem phase_approx {q y d x u : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1) :
    |phase q y d x u - q/2| ≤ 2 * Real.sqrt x * (q+y+d) := by
  have hx' := sub_nonneg.mpr hx.2
  have hp := hx.1
  have hr : Real.sqrt (x*(1-x)*q*y) ≤ Real.sqrt x * (q+y+d) := by
    rw [mul_assoc x, mul_assoc x, Real.sqrt_mul hp]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hq (sub_le_self (1:ℝ) hp)) hy)).trans ?_
    rw [Real.sqrt_mul hq]
    nlinarith [sq_nonneg (Real.sqrt q-Real.sqrt y),Real.sq_sqrt hq,Real.sq_sqrt hy]
  have hxq := mul_le_mul_of_nonneg_right ((Real.le_sqrt hp hp).mpr (by nlinarith [hx.2])) (show 0 ≤ q+y+d by positivity)
  have hg := Real.sqrt_nonneg (x*(1-x)*q*y)
  unfold phase
  rw [abs_le]
  constructor <;> linarith only [hr,hxq,mul_nonneg hp hq,mul_nonneg hp hy,
    mul_nonneg hp hd,mul_le_mul_of_nonneg_right hu.1 hg,mul_le_mul_of_nonneg_right hu.2 hg]

/-- The phase tends uniformly to q/2 relative to total squared
length, including both signs and every point along the boundary gap. -/
theorem lossPhase_approx (n : ℕ) {α σ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (i : ℕ)
    (hσ : σ ∈ Icc (-1:ℝ) 1) (p : Columns (n+2) × ℝ × ℝ × ℝ)
    (hx : p.2.1 ∈ Icc (0:ℝ) 1) (ht : p.2.2.1 ∈ Icc (0:ℝ) 1)
    (hr : p.2.2.2 ∈ Icc (0:ℝ) 1) :
    |lossPhase n α i σ p - colSq p.1.2 / 2| ≤
      2 * Real.sqrt p.2.1 * (colSq p.1.2 + colSq p.1.1 + knownCritical n α 0) := by
  have h₁ := stats_data n hα
  have h₂ := stats_bound n hα
  have hp := yPath_mem n α p.1 ht
  have hy := (le_min (h₁.yn p.1) (h₂.yn p.1)).trans hp.1
  have hz := add_le_add_left hp.2 (dStat p.1)
  rw [← max_add_add_right] at hz
  have hb := hz.trans (max_le (h₁.bound p.1) (h₂.bound p.1))
  have hu : (if i = 1 then σ else σ * p.2.2.2) ∈ Icc (-1:ℝ) 1 := by
    split
    · exact hσ
    exact ⟨by nlinarith [hr.2,mul_le_mul_of_nonneg_right hσ.1 hr.1],
      (mul_le_of_le_one_left hr.1 hσ.2).trans hr.2⟩
  exact (phase_approx (q := colSq p.1.2) (by unfold colSq; positivity) hy (h₁.dn p.1) hx hu).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb]) (by positivity))

end CLRT.ABC
