module

public import CLRT.CriticalBoundaryAmplitude
public import CLRT.RateThreshold
public import CLRT.OracleCut

/-! Uniform control of the boundary cancellation at the critical level. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.Volterra
namespace CLRT.ABC
variable {U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D v t q ξ c d p : ℝ}

private theorem critical_cut (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 0 ≤ q →
      (1+q)*|1-knownCritical n α q| ≤ K := by
  have hz₂ := (threshold_regimes hα).2.1.mp ht
  have hz : zStar hα = 1 := by nlinarith [(zStar_spec hα).1]
  obtain ⟨B,hB,h⟩ := Oracle.cut_rate n hα
  let C := Real.sqrt (knownCritical n α 0)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨1+(B+C+1)*(C+1),le_add_of_nonneg_right (by positivity),?_⟩
  intro q hq
  let c := knownCritical n α q
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα q
  have hu : Real.sqrt c ≤ C := Oracle.cut_upper n hα q
  have he : q*|Real.sqrt c-1| ≤ B := by
    rcases hq.eq_or_lt with hq|hq
    · rw [← hq, zero_mul]
      exact hB.le
    · rw [← hz]
      exact h q hq
  have ha : |Real.sqrt c-1| ≤ C+1 := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg c]
  change (1+q)*|1-c| ≤ _
  rw [show 1-c = -(Real.sqrt c-1)*(Real.sqrt c+1) by
    nlinarith [Real.sq_sqrt hc.le],abs_mul,abs_neg,abs_of_pos (by positivity : 0 < Real.sqrt c+1),
    ← mul_assoc]
  exact (mul_le_mul (show (1+q)*|Real.sqrt c-1| ≤ B+C+1 by linarith)
    (add_le_add_left hu _) (by positivity) (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem exact_offset (hq : 0 ≤ q) (hc : 0 < c) (hd : d ≤ q+c) (l : ℝ) :
    d+(1+l*q)*(Y c q d-c) = d*(q/(q+c))*(1-l*c) := by
  have hp := add_pos_of_nonneg_of_pos hq hc
  rw [Y,max_eq_right (mul_nonneg hc.le (sub_nonneg.mpr ((div_le_one hp).mpr hd)))]
  field_simp
  ring

private theorem offset_large (hq : 0 ≤ q) (hc : 0 < c) (hd : q+c < d)
    {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    (1+q)*|d+(1+l*q)*(Y c q d-c)| ≤ 2*(1+d)^3 := by
  have hd₀ : 0 < d := by linarith
  have hy : Y c q d = 0 := by
    refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le
      (sub_nonpos.mpr ((one_le_div (by positivity : 0 < q+c)).mpr hd.le)))
  rw [hy,zero_sub,mul_neg,← sub_eq_add_neg]
  have hn : 0 ≤ (1+l*q)*c := by have := hl.1; positivity
  have hu : (1+l*q)*c ≤ (1+d)*(1+d) := by
    have he : l*q ≤ q := mul_le_of_le_one_left hq hl.2
    exact mul_le_mul (by linarith) (by linarith) hc.le (by positivity)
  have hh : |d-(1+l*q)*c| ≤ 2*(1+d)^2 := by
    rw [abs_le]
    constructor <;> nlinarith
  exact (mul_le_mul (show 1+q ≤ 1+d by linarith) hh (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private theorem offset_small (hq : 0 ≤ q) (hc : 0 < c) (hd : d ∈ Icc 0 (q+c))
    {l K : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hK : 1 ≤ K) (hcut : (1+q)*|1-c| ≤ K) :
    (1+q)*|d+(1+l*q)*(Y c q d-c)| ≤
      K*(1+d)^3 * (1+(1+q)*(1-l)) := by
  have hd₀ := hd.1
  have hk : 0 < K := zero_lt_one.trans_le hK
  have h₀ := sub_nonneg.mpr hl.2
  have h₁ : |1-l*c| ≤ (1-l)+|1-c| := by
    rw [show 1-l*c=1-l+l*(1-c) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h₀,abs_mul,abs_of_nonneg hl.1]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hl.2) _
  have h₂ : (1+q)*|1-l*c| ≤ K*(1+(1+q)*(1-l)) := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+q)
    have h₄ := mul_le_mul_of_nonneg_right hK (show 0 ≤ (1+q)*(1-l) by positivity)
    linarith
  have h₅ : d*(q/(q+c)) ≤ (1+d)^3 := by
    have h : q/(q+c) ≤ 1 := (div_le_one (by positivity : 0 < q+c)).mpr (by linarith)
    exact (mul_le_of_le_one_right hd₀ h).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by decide)))
  rw [exact_offset hq hc hd.2,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d*(q/(q+c))),
    mul_left_comm]
  exact (mul_le_mul h₅ h₂ (by positivity) (by positivity)).trans_eq (by ring)

/-- The bound covers both branches of the clipped rejection boundary.
A third power of the first-column length absorbs the branch with d > q+c. -/
theorem critical_offset (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : α = alphaZero) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d l : ℝ, 0 ≤ q → 0 ≤ d → l ∈ Icc (0:ℝ) 1 →
      let c := knownCritical n α q
      (1+q)*|d+(1+l*q)*(Y c q d-c)| ≤ K*(1+d)^3*(1+(1+q)*(1-l)) := by
  obtain ⟨K,hK,h⟩ := critical_cut n hα ht
  refine ⟨K+2,by linarith,?_⟩
  intro q d l hq hd hl c
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα q
  rcases le_or_gt d (q+c) with hh|hh
  · exact offset_small hq hc ⟨hd,hh⟩ hl (by linarith) ((h q hq).trans (by linarith))
  · refine (offset_large hq hc hh hl).trans ?_
    have hm := mul_le_mul_of_nonneg_right (show 2 ≤ K+2 by linarith)
      (show 0 ≤ (1+d)^3 by positivity)
    exact hm.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ 2*(1+d)^3).trans hm)
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hl.2))))

end CLRT.ABC

