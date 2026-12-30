module

public import CLRT.AngularIter
public import CLRT.KummerSeriesDefs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy estimates on nested disks for the angular derivatives in `lem:angular`. -/

@[expose] public section
noncomputable section
open Set Metric

namespace CLRT.Kummer

private theorem nested_derivative {R Q δ B : ℝ} (hR : 0 < R) (hQ : 0 ≤ Q)
    (hd : 0 < δ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ x ∈ closedBall (0:ℂ) R, ‖f x‖ ≤ B) (h : ℕ) (s : ℂ) (hs : ‖s‖ + h ≤ Q)
    {x : ℂ} (hx : ‖x‖ + h*δ ≤ R) : ‖iterD s h f x‖ ≤ B * (Q + R/δ)^h := by
  induction h generalizing x s with
  | zero =>
    rw [iterD_zero, pow_zero, mul_one]
    exact hb x (by simpa only [mem_closedBall,dist_zero_right,Nat.cast_zero,zero_mul,add_zero]
      using hx)
  | succ h ih =>
    rw [Nat.cast_succ] at hs hx
    have hs' : ‖s+1‖ + h ≤ Q := by
      have hn := norm_add_le s (1:ℂ)
      rw [norm_one] at hn
      linarith
    have ha : closedBall x δ ⊆ closedBall 0 R := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hd.le]
    have hd' : ‖deriv (iterD (s+1) h f) x‖ ≤ B * (Q + R/δ)^h / δ := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      · have hg : AnalyticOnNhd ℂ (iterD (s+1) h f) (closedBall 0 R) :=
          fun y hy => iterD_analytic _ _ (hf _ hy)
        exact (hg.differentiableOn.mono (closure_ball_subset_closedBall.trans ha)).diffContOnCl
      · intro y hy
        apply ih _ hs'
        have ht := dist_triangle y x 0
        rw [dist_zero_right, dist_zero_right, mem_sphere.mp hy] at ht
        linarith
    have hbase := ih (x := x) _ hs' (by linarith)
    have hsq : ‖s‖ ≤ Q := by linarith [Nat.cast_nonneg (α := ℝ) h]
    have hxr : ‖x‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using ha (mem_closedBall_self hd.le)
    rw [iterD_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hsq hbase (norm_nonneg _) hQ)
      (mul_le_mul hxr hd' (norm_nonneg _) hR.le)).trans_eq ?_
    rw [pow_succ]
    ring

/-- `lem:angular`. Uniform Cauchy estimate with factorial growth only in
the number of differentiations. Both the number of differentiations
and the parameter may increase with j. -/
theorem iterD_bound {v R : ℝ} (hv : 0 < v) (hR : v < R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (j h : ℕ), h ≤ j → ∀ s : ℂ, ‖s‖ ≤ (j:ℝ)+2 →
      ∀ (f : ℂ → ℂ) (B : ℝ), 0 ≤ B → AnalyticOnNhd ℂ f (closedBall 0 R) →
      (∀ x ∈ closedBall (0:ℂ) R, ‖f x‖ ≤ B) →
      ∀ x ∈ closedBall (0:ℂ) v, ‖iterD s h f x‖ ≤ B * K^j * h.factorial := by
  have hR' := hv.trans hR
  have hδ := sub_pos.mpr hR
  let C := 4 + R/(R-v)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Real.exp C, Real.one_le_exp_iff.mpr hC.le, ?_⟩
  intro j h hh s hs f B hB hf hb x hx
  rcases j with _|j
  · have : h = 0 := Nat.eq_zero_of_le_zero hh
    simp only [this, iterD_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact hb _ (closedBall_subset_closedBall hR.le hx)
  let J := ((j+1:ℕ):ℝ)
  have hJ : 1 ≤ J := by unfold J; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hJ' := zero_lt_one.trans_le hJ
  have hh' : (h:ℝ) ≤ J := by unfold J; exact_mod_cast hh
  have hs' : ‖s‖ + h ≤ 4*J := by change ‖s‖ ≤ J+2 at hs; linarith
  have hx' : ‖x‖ + h*((R-v)/J) ≤ R := by
    rw [mem_closedBall, dist_zero_right] at hx
    have hu := mul_le_mul_of_nonneg_right hh' (div_pos hδ hJ').le
    rw [mul_div_cancel₀ _ hJ'.ne'] at hu
    linarith
  refine (nested_derivative hR' (by positivity) (div_pos hδ hJ') hf hb h s hs' hx').trans ?_
  rw [show 4*J + R/((R-v)/J) = J*C by unfold C; field_simp, ← Real.exp_natCast_mul,
    mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  exact (div_le_iff₀ (by positivity : (0:ℝ) < h.factorial)).mp
    (Real.pow_div_factorial_le_exp (J*C) (by positivity) h)

end CLRT.Kummer
