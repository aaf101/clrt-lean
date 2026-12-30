module

public import CLRT.AngularAmplitudeDefs
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric majorants for the angular amplitude

The disk condition bounds the argument of the weight series. The
remaining power factor stays on the principal branch throughout the disk.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace CLRT.Kummer

variable {ε R W : ℝ} {s x : ℂ} {w : ℕ → ℂ}

theorem amplitude_radius (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) : R < 1 := by
  rw [mul_add,mul_one] at hε
  exact lt_trans (lt_add_of_pos_right _ (mul_pos hR (Real.exp_pos _))) hε

theorem amplitude_slit (hR : R < 1) (hx : x ∈ closedBall (0:ℂ) R) :
    1-x ∈ Complex.slitPlane := by
  rw [mem_closedBall,dist_zero_right] at hx
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.one_re]
  exact Or.inl (sub_pos.mpr ((Complex.re_le_norm x).trans_lt (hx.trans_lt hR)))

private theorem amplitude_ratio (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) :
    Real.exp ε * (R/(1-R)) ∈ Ioo (0:ℝ) 1 := by
  have h := sub_pos.mpr (amplitude_radius hR hε)
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_lt_one h]
  linarith

/-- `lem:angular`. Pointwise geometric control of the unscaled weight
series on the full closed disk. -/
theorem amplitude_geometric (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) (m : ℕ) (hx : x ∈ closedBall (0:ℂ) R) :
    ‖w m * (x/(1-x))^m‖ ≤ W * (Real.exp ε * (R/(1-R)))^m := by
  have h : 0 < 1-R := sub_pos.mpr (amplitude_radius hR hε)
  have hr : ‖x/(1-x)‖ ≤ R/(1-R) := by
    rw [mem_closedBall,dist_zero_right] at hx
    rw [norm_div]
    refine div_le_div₀ hR.le hx h ?_
    simpa only [norm_one] using
      (sub_le_sub_left hx ‖(1:ℂ)‖).trans (norm_sub_norm_le (1:ℂ) x)
  rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
  have hm := hw m
  rw [mul_comm ε,Real.exp_natCast_mul] at hm
  exact mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hr m) (by positivity) (by positivity)

/-- `lem:angular`. The weight series itself converges absolutely at
every point of the admissible disk. -/
theorem amplitude_summable (hR : 0 < R) (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) (hx : x ∈ closedBall (0:ℂ) R) :
    Summable (fun m : ℕ => w m * (x/(1-x))^m) := by
  have h := amplitude_ratio hR hε
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h.1.le h.2).mul_left W)
    (fun m => amplitude_geometric hR hε hW hw m hx)

private theorem prefactor_bound (hr : R < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, ‖s+1/2‖ ≤ 1 →
      ∀ x ∈ closedBall (0:ℂ) R, ‖(1-x)^(-s-1/2)‖ ≤ K := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => (1-p.1)^p.2)
      (closedBall 0 R ×ˢ closedBall 0 1) :=
    (continuousOn_const.sub continuousOn_fst).cpow continuousOn_snd
      (fun _ hp => amplitude_slit hr hp.1)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    ).exists_bound_of_continuousOn hc
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s hs x hx
  have h : -s-1/2 ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,sub_eq_add_neg,← neg_add,norm_neg]
    exact hs
  exact (hK (x,-s-1/2) ⟨hx,h⟩).trans (le_max_right _ _)

/-- `lem:angular`. A single summable majorant bounds all the angular
terms uniformly in the admissible exponent, weights, and argument. -/
theorem amplitude_majorant (ε R W : ℝ) (hR : 0 < R)
    (hε : R*(1+Real.exp ε) < 1) (hW : 0 ≤ W) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (s : ℂ) (w : ℕ → ℂ),
      ‖s+1/2‖ ≤ 1 → (∀ m : ℕ, ‖w m‖ ≤ W*Real.exp (ε*m)) →
      ∀ m : ℕ, ∀ x ∈ closedBall (0:ℂ) R,
        ‖(1-x)^(-s-1/2) * (w m * (x/(1-x))^m)‖ ≤ u m := by
  obtain ⟨K,hK,hb⟩ := prefactor_bound (amplitude_radius hR hε)
  have h := amplitude_ratio hR hε
  refine ⟨_,((summable_geometric_of_lt_one h.1.le h.2).mul_left W).mul_left K,?_⟩
  intro s w hs hw m x hx
  rw [norm_mul]
  exact mul_le_mul (hb s hs x hx) (amplitude_geometric hR hε hW hw m hx)
    (norm_nonneg _) hK.le

end CLRT.Kummer
