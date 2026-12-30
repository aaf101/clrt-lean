module

public import CLRT.FirstLimitCritical
public import CLRT.PoleCalibrationAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional comparison with the projection on the second column

Appendix `sec:dirproof` uses the observed critical value, whose square root
approaches the normal cutoff at inverse squared column length. The CLRT
rejects whenever the absolute projection reaches beyond this cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.Oracle

/-- Appendix `sec:dirproof`. The largest square-root cutoff occurs at zero. -/
theorem cut_upper (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    Real.sqrt (knownCritical n α q) ≤ Real.sqrt (knownCritical n α 0) :=
  Real.sqrt_le_sqrt (FirstOrder.cutoff_upper (n+1) hα q)

/-- Appendix `sec:dirproof`. The same upper bound covers the limiting cutoff. -/
theorem zStar_le_cut (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    zStar hα ≤ Real.sqrt (knownCritical n α 0) := by
  have h := le_of_tendsto (FirstOrder.cutoff_limit (n+1) hα).sqrt
    (Eventually.of_forall (cut_upper n hα))
  rwa [Real.sqrt_sq (zStar_spec hα).1.le] at h

private theorem cut_square_rate (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, 0 < q → q * |knownCritical n α q - zStar hα ^ 2| ≤ B := by
  obtain ⟨B,hB,h⟩ := Scale.pole_axis n hα (sq_pos_of_pos (zStar_spec hα).1)
    (FirstOrder.zStar_cdf hα)
  obtain ⟨A,hA⟩ := eventually_atTop.1 h
  have h₀ : 0 < knownCritical n α 0 := FirstOrder.cutoff_positive (n+1) hα 0
  refine ⟨B + |A| *(knownCritical n α 0 + zStar hα ^ 2), by positivity, ?_⟩
  intro q hq
  have hc : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  by_cases hl : A ≤ q + knownCritical n α q
  · have he := (hA _ hl).1
    rw [axisCut_on_curve n hα hq.le] at he
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le) (abs_nonneg _)).trans
      ((le_div_iff₀ (add_pos hq hc)).mp he)
  · have ha : q ≤ |A| := le_trans (by linarith : q ≤ A) (le_abs_self A)
    have hu : knownCritical n α q ≤ knownCritical n α 0 := FirstOrder.cutoff_upper (n+1) hα q
    apply le_trans _ (le_add_of_nonneg_left hB.le)
    exact mul_le_mul ha (abs_le.mpr ⟨by linarith [sq_nonneg (zStar hα)],
      by linarith [sq_nonneg (zStar hα)]⟩) (abs_nonneg _) (abs_nonneg _)

/-- Appendix `sec:dirproof`, using `eq:calibration-large`. The square-root
cutoff differs from its limit by at most a constant divided by q. -/
theorem cut_rate (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 0 < q →
      q * |Real.sqrt (knownCritical n α q) - zStar hα| ≤ K := by
  obtain ⟨B,hB,he⟩ := cut_square_rate n hα
  have hz := (zStar_spec hα).1
  refine ⟨B / zStar hα, div_pos hB hz, ?_⟩
  intro q hq
  have hc : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  have hh : zStar hα ≤ |Real.sqrt (knownCritical n α q) + zStar hα| :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _)
  rw [le_div_iff₀ hz,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) hq.le)
  rw [← abs_mul,mul_comm (_ - _),← sq_sub_sq,Real.sq_sqrt hc.le]
  exact he q hq

private theorem unit_dot {k : ℕ} (T S : Fin k → ℝ) (d : ℝ) :
    colDot (d⁻¹ • T) S = colDot S T / d := by
  simp only [colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem projection_bound {k : ℕ} {c : ℝ} (hc : 0 < c) (S T : Fin k → ℝ)
    (ht : 0 < colSq T) (ha : lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c) :
    |colDot ((Real.sqrt (colSq T))⁻¹ • T) S| ≤ Real.sqrt c := by
  rw [unit_dot, Real.le_sqrt (abs_nonneg _) hc.le,sq_abs,div_pow,Real.sq_sqrt ht.le]
  rcases le_total (colSq S) c with hs|hs
  · apply le_trans _ hs
    rw [← sub_nonneg,← projection_sq S T ht]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [div_le_iff₀ ht]
    exact ((lr_le_iff_det _ _ _ c hc).mp ha).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hs]) hc.le)

private theorem reject_ge_projection (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (S T : Fin (n+2) → ℝ) (ht : 0 < colSq T) :
    (oracle ((Real.sqrt (colSq T))⁻¹ • T) (Real.sqrt (knownCritical n α (colSq T)))).reject (S,T) ≤
      (asTest (knownRule n hα) (n+2)).reject (S,T) := by
  rw [knownRule,clrt_reject]
  simp only [oracle]
  have hc : 0 < knownCritical n α (colSq T) := FirstOrder.cutoff_positive (n+1) hα _
  split
  · rename_i hr
    rw [ite_eq_left (lt_of_not_ge fun ha => hr.not_ge (projection_bound hc S T ht ha))]
  · split <;> norm_num

private theorem slice_integrable {k : ℕ} (τ : Test (Columns k)) (m T : Fin k → ℝ) :
    Integrable (fun s => τ.reject (s,T)) (Conditional.gaussian m) :=
  (show Test (Fin k → ℝ) from ⟨fun s => τ.reject (s,T),
    τ.measurable.comp (measurable_id.prodMk measurable_const),
    fun s => τ.bounds (s,T)⟩).integrable _

private theorem projected_miss {k : ℕ} (a z : ℝ) (u T : Fin k → ℝ) :
    FirstOrder.miss z (colDot ((Real.sqrt (colSq T))⁻¹ • T) (a • u)) =
      FirstOrder.miss z (|a| * (|colDot u T| / Real.sqrt (colSq T))) := by
  have hm (x : ℝ) : FirstOrder.miss z x = FirstOrder.miss z |x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,FirstOrder.miss_even]
  have hd : colDot (a • u) T = a * colDot u T := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [unit_dot,hd,hm,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_div_assoc]

/-- Appendix `sec:dirproof`, conditional acceptance bound in `cor:rate`.
Given the observed second column, the CLRT can accept only inside
the interval for the projection of S onto the line spanned by T. -/
theorem cond_miss (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (a : ℝ)
    (u T : Fin (n+2) → ℝ) (hu : colSq u = 1) (ht : 0 < colSq T) :
    1 - (∫ s, (asTest (knownRule n hα) (n+2)).reject (s,T) ∂Conditional.gaussian (a • u)) ≤
      FirstOrder.miss (Real.sqrt (knownCritical n α (colSq T)))
        (|a| * (|colDot u T| / Real.sqrt (colSq T))) := by
  have he : colSq ((Real.sqrt (colSq T))⁻¹ • T) = colSq u := by
    rw [colSq_smul,inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne',hu]
  rw [← projected_miss,sub_le_comm,← oracle_conditional_power _ (he.trans hu) _ _ T]
  exact integral_mono (slice_integrable _ _ _) (slice_integrable _ _ _)
    (fun s => reject_ge_projection n hα s T ht)

end CLRT.Oracle
