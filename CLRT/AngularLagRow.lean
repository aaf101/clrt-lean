module

public import CLRT.AngularDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common geometric row estimate

After removing a positive scalar from every column the finite angular
transformation has the same geometric estimate. This permits the three
applications in `lem:flat` to use a single ratio.
-/

@[expose] public section
noncomputable section

open Set Metric CLRT.Kummer
namespace CLRT.Volterra

variable {a S H W v ε : ℝ}

theorem shift_norm {s : ℂ} (hs : ‖s+1/2‖ ≤ 1) : ‖s‖ ≤ 2 := by
  have h := norm_sub_le (s+1/2) (1/2)
  rw [add_sub_cancel_right,norm_div,norm_one,Complex.norm_two] at h
  linarith

/-- `lem:flat`. On positive bounded scales the power prefactor is bounded
uniformly for the full compact set of admissible exponents. -/
theorem cpow_uniform (ha : 0 < a) (S : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s l : ℂ, ‖s+1/2‖ ≤ 1 → a ≤ l.re → ‖l‖ ≤ S → ‖l^(-s)‖ ≤ D := by
  let V := closedBall (0:ℂ) S ∩ {l : ℂ | a ≤ l.re}
  have hv : IsCompact V := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn (fun p : ℂ × ℂ => p.1^(-p.2)) (V ×ˢ closedBall 0 2) :=
    continuousOn_fst.cpow continuousOn_snd.neg
      (fun _ hp => Complex.mem_slitPlane_iff.mpr (Or.inl (ha.trans_le hp.1.2)))
  obtain ⟨D,hD⟩ := (hv.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s l hs hl hS
  refine (hD (l,s) ⟨⟨?_,hl⟩,?_⟩).trans (le_max_right _ _)
  · simpa only [mem_closedBall,dist_zero_right] using hS
  · simpa only [mem_closedBall,dist_zero_right] using shift_norm hs

private theorem unscaled_column (hH : 0 < H)
    {b w : ℕ → ℂ} {u : ℝ} (hu : 0 < u)
    (hb : ∀ m : ℕ, ‖b m‖ ≤ H * Real.exp (H*Real.sqrt (m+1)) * u)
    (hw : ∀ m : ℕ, ‖w m‖ ≤ W * Real.exp (ε*m)) (m : ℕ) :
    ‖b m * w m / (u:ℂ)‖ ≤
      max H (H*W) * Real.exp (max H (H*W)*Real.sqrt (m+1)+ε*m) := by
  have hC := hH.trans_le (le_max_left H (H*W))
  rw [norm_div,Complex.norm_of_nonneg hu.le,norm_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (hb m) (hw m) (norm_nonneg _) (by positivity)) hu.le).trans ?_
  rw [mul_right_comm _ u, mul_div_cancel_right₀ _ hu.ne',mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) le_rfl))
    (Real.exp_pos _).le hC.le

private theorem act_rescale (s l : ℂ) (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u) (j : ℕ) :
    ‖act (entry s l) (fun m => b m / (u:ℂ)) j‖ = ‖act (entry s l) b j‖ / u := by
  simp only [act,← mul_div_assoc,← Finset.sum_div,norm_div,Complex.norm_of_nonneg hu.le]

private theorem row_remove (s l : ℂ) (b : ℕ → ℂ) {u : ℝ} (hu : 0 < u)
    (hl : 0 < l.re) (hv : 0 < v) (j : ℕ) {A : ℝ}
    (hb : ((j:ℝ)+1) * rowNorm s l (fun m => b m / (u:ℂ)) j * (v*‖l‖)^j ≤ A) :
    ‖act (entry s l) b j‖ * (v*l.re)^j ≤ A * u := by
  rw [← div_le_iff₀ hu,mul_div_right_comm,← act_rescale _ _ _ hu]
  have hn : ‖act (entry s l) (fun m => b m / (u:ℂ)) j‖ ≤
      rowNorm s l (fun m => b m / (u:ℂ)) j := norm_sum_le _ _
  have hp := (norm_nonneg _).trans hn
  exact (mul_le_mul (hn.trans (le_mul_of_one_le_left hp
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))) (pow_le_pow_left₀
      (mul_nonneg hv.le hl.le) (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hv.le) j)
    (by positivity) (by positivity)).trans hb

/-- `lem:flat`. The transformation is uniformly bounded with the same
geometric base for every positive scale factor u in the column bound. -/
theorem lag_row_bound (hv : 0 < v) (he : v*(1+Real.exp ε)<1)
    (ha : 0 < a) (S W : ℝ) (hH : 0 < H) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ {s l : ℂ} {b w : ℕ → ℂ} {u : ℝ},
        ‖s+1/2‖ ≤ 1 → a ≤ l.re → ‖l‖ ≤ S → 0 < u →
        (∀ m : ℕ, ‖b m‖ ≤ H * Real.exp (H*Real.sqrt (m+1)) * u) →
        (∀ m : ℕ, ‖w m‖ ≤ W * Real.exp (ε*m)) →
        ∀ j : ℕ, ‖act (entry s l) (fun m => b m * w m) j‖ * (v*l.re)^j ≤ C*ρ^j*u := by
  obtain ⟨D,hD,hb⟩ := cpow_uniform ha S
  obtain ⟨ρ,hρ,C,hC,h⟩ := act_geometric hv he (hH.trans_le (le_max_left H (H*W))) hD
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro s l b w u hs hl hS hu hg hw j
  have h₀ := ha.trans_le hl
  have hrow := h hs (Complex.ne_zero_of_re_pos h₀) (hb s l hs hl hS)
    (unscaled_column hH hu hg hw) j
  exact row_remove s l (fun m => b m * w m) hu h₀ hv j hrow

end CLRT.Volterra
