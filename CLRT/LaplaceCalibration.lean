module

public import CLRT.LaplaceFixed
public import CLRT.LaplaceApprox
public import CLRT.FirstLimitCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential accuracy for the actual critical value

This proves `lem:cal` for every nontrivial level. The inversion is
performed once. Only the truncation constants vary with the endpoint.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Laplace

variable {α : ℝ}

private theorem calibration_identity (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {q : ℝ} (hq : 0 ≤ q) :
    (↑(Calibration.M (chiCalibration n) (knownCritical n α q)
      (q + knownCritical n α q)) : ℂ) = G (zStar hα ^ 2 : ℝ) := by
  rw [knownCritical,max_eq_left hq,(Calibration.cutoff_spec (chiCalibration n) hα hq).2,
    G_real (sq_pos_of_pos (zStar_spec hα).1),FirstOrder.zStar_cdf hα]

private theorem residual_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {d c : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hc : c = zStar hα^2) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
      ‖G c - G (knownCritical n α q) - LT (q/2) d (A n (knownCritical n α q))‖ ≤
        M * Real.exp (-(q/2)*d) := by
  subst c
  let y := zStar hα^2
  have hy : 0 < y := sq_pos_of_pos (zStar_spec hα).1
  obtain ⟨M,hM,h⟩ := trial n (H_vanish n) (H_lead n) (half_pos hy)
    (show y/2 ≤ y+1 by linarith) hd
  have ht : Tendsto (knownCritical n α) atTop (𝓝 y) := FirstOrder.cutoff_limit (n+1) hα
  refine ⟨M,hM,?_⟩
  filter_upwards [ht.eventually (Icc_mem_nhds (half_lt_self hy) (lt_add_one y)),
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually h,
      eventually_ge_atTop 0] with q hq hp hq'
  have hu := hp _ hq
  dsimp only [id] at hu
  rwa [mul_div_cancel₀ _ two_ne_zero,calibration_identity n hα hq'] at hu


/-- `lem:cal`. The same density is used at every truncation point. -/
def C₀ (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : ℂ → ℂ :=
  inverseDensity (B n (zStar hα^2))

theorem calibration_error (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
      ‖(knownCritical n α q:ℂ) - (↑(zStar hα^2:ℝ):ℂ) - LT (q/2) d (C₀ n hα)‖ ≤
        M * Real.exp (-(q/2)*d) := by
  let c := zStar hα^2
  have hc : 0 < c := sq_pos_of_pos (zStar_spec hα).1
  obtain ⟨R,b,hR,hb,hbound,hB⟩ := B_disk n hc
  obtain ⟨M,hM,h⟩ := inverse_error hR hB hd
  obtain ⟨K,hK,h'⟩ := residual_bound n hα hd (c := c) rfl
  have ht : Tendsto (knownCritical n α) atTop (𝓝 c) := FirstOrder.cutoff_limit (n+1) hα
  have hz : Tendsto (fun q => (knownCritical n α q:ℂ) - (c:ℂ)) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp ht).sub_const (c:ℂ)
  refine ⟨3*(K/b)+M,by positivity,?_⟩
  filter_upwards [hz.eventually (closedBall_mem_nhds (0:ℂ) (half_pos hR)),h',
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually h] with q hq hr hi
  let z := (knownCritical n α q:ℂ) - (c:ℂ)
  have hs := hbound z (closedBall_subset_ball (half_lt_self hR) hq)
  have hn := norm_pos_iff.mp (hb.trans_le hs)
  refine (hi z hq).trans ?_
  rw [add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)) le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
    ((residual n (q/2) d c (knownCritical n α q) hn).le.trans hr)


/-- Appendix `sec:logproof`, `lem:cal`. At k = n+2 a single analytic
density on the unit disk gives exponential accuracy for each truncation
point. The bound is for the critical value of the actual CLRT. -/
theorem lemma_cal (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    AnalyticOnNhd ℂ (C₀ n hα) (ball 0 1) ∧
    C₀ n hα 0 = (↑((n:ℝ)+1):ℂ) * ↑(zStar hα^2:ℝ) / 2 ∧
    (∀ r ∈ Ico (0:ℝ) 1, (C₀ n hα r).im = 0) ∧
    ∀ d ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, 0 < M ∧ ∀ᶠ q : ℝ in atTop,
      ‖(knownCritical n α q:ℂ) - (↑(zStar hα^2:ℝ):ℂ) - LT (q/2) d (C₀ n hα)‖ ≤
        M * Real.exp (-(q/2)*d) := by
  have hc := sq_pos_of_pos (zStar_spec hα).1
  obtain ⟨R,_,hR,_,_,hB⟩ := B_disk n hc
  refine ⟨inverseDensity_analytic hR hB,?_,fun _ hr =>
    inverseDensity_real hR hB (B_real n hc) hr,fun _ hd => calibration_error n hα hd⟩
  rw [C₀,inverseDensity_zero,B_zero n hc,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

end CLRT.Laplace
