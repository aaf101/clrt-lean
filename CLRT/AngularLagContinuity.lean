module

public import CLRT.VolterraCancellation
public import CLRT.LaplaceLT
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity and finite integration of the moving angular coefficients

On a positive scale the triangular transformation has continuous
entries. At each order it has only finitely many columns, so the
truncated transform commutes with it.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric CLRT.Kummer
namespace CLRT.Volterra

variable {F : ℂ → ℂ} {s L c : ℂ} {w : ℕ → ℝ → ℂ} {d : ℝ}

private theorem entry_cont (hL : d < L.re) (s : ℂ) (m j : ℕ) :
    ContinuousOn (fun x : ℝ => entry s (L-x) m j) (Icc 0 d) := by
  have hc : Continuous (fun x : ℝ => L-x) := by fun_prop
  apply ContinuousOn.mul _ continuousOn_const
  apply hc.continuousOn.cpow_const
  intro x hx
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.ofReal_re]
  exact Or.inl (sub_pos.mpr (hx.2.trans_lt hL))

/-- `lem:flat`. The coefficient at a fixed cutoff is continuous in ξ. -/
theorem B_continuous (hL : d < L.re) (hw : ∀ m, ContinuousOn (w m) (Icc 0 d)) (j : ℕ) :
    ContinuousOn (fun x : ℝ => B s (L-x) c (fun m => w m x) j) (Icc 0 d) := by
  unfold B act
  apply continuousOn_finsetSum
  intro m _
  have h : Continuous (fun x : ℝ => (s+(m:ℂ),(L-x)*c/2)) := by fun_prop
  exact (entry_cont hL s m (j-m)).mul ((continuous_M.comp h).continuousOn.mul (hw m))

/-- `lem:flat`. A compact subdisk of bounded analyticity can always be
chosen to cover the entire lag interval. -/
theorem lag_disk (hd : d < 1) (hf : AnalyticOnNhd ℂ F (ball 0 1)) :
    ∃ R A : ℝ, d < R ∧ 0 ≤ A ∧ AnalyticOnNhd ℂ F (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A := by
  obtain ⟨R,hr,hu⟩ := exists_between hd
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball hu))
  exact ⟨R,max 0 A,hr,le_max_left _ _,hf.mono (ball_subset_ball hu.le),
    fun _ hz => (hA _ (ball_subset_closedBall hz)).trans (le_max_right _ _)⟩

private theorem kernel_cont (hd : d < 1) (hf : AnalyticOnNhd ℂ F (ball 0 1))
    (s L c : ℂ) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => kernel_M F s (L-p.1) c m p.2)
      (Icc 0 d ×ˢ Icc 0 d) := by
  obtain ⟨R,A,hR,hA,ha,hb⟩ := lag_disk hd hf
  have h : Continuous (fun p : ℝ × ℝ => (s,L-p.1,c,(p.2:ℂ))) := by fun_prop
  apply (kernel_M_joint_continuous hA ha hb m).comp h.continuousOn
  intro p hp
  change (p.2:ℂ) ∈ ball (0:ℂ) R
  rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hp.2.1]
  exact hp.2.2.trans_lt hR

/-- `lem:flat`. Continuity on the square includes both axes and the
diagonal separating the two triangular regions of integration. -/
theorem lagCoeff_continuous (hd : d < 1) (hL : d < L.re)
    (hf : AnalyticOnNhd ℂ F (ball 0 1)) (hw : ∀ m, ContinuousOn (w m) (Icc 0 d)) (j : ℕ) :
    ContinuousOn (Function.uncurry (lagCoeff F s L c w j)) (Icc 0 d ×ˢ Icc 0 d) := by
  change ContinuousOn (fun p : ℝ × ℝ => lagCoeff F s L c w j p.1 p.2) _
  unfold lagCoeff act
  apply continuousOn_finsetSum
  intro m _
  exact ((entry_cont hL s m (j-m)).comp (s := Icc 0 d ×ˢ Icc (0:ℝ) d) continuousOn_fst (fun _ hp => hp.1)).mul
    ((kernel_cont hd hf s L c m).mul ((hw m).comp (s := Icc 0 d ×ˢ Icc (0:ℝ) d) continuousOn_fst (fun _ hp => hp.1)))

private theorem transform_act (hd : 0 ≤ d) (A : ℕ → ℕ → ℂ) (g : ℕ → ℂ → ℂ)
    (b : ℕ → ℂ) (j : ℕ) (q : ℝ)
    (hg : ∀ m, ContinuousOn (fun r : ℝ => g m r) (Icc 0 d)) :
    (∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ) * act A (fun m => g m r * b m) j) =
      act A (fun m => Laplace.LT (q/2) d (g m) * b m) j := by
  have he (r : ℝ) : (Real.exp (-q*r/2):ℂ) = Complex.exp (-(↑(q/2):ℂ)*r) := by
    rw [show -q*r/2 = -(q/2)*r by ring,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg]
  unfold act
  simp_rw [he,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [Laplace.LT,← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    ring
  · intro m _
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact ContinuousOn.mul (by fun_prop) (continuousOn_const.mul ((hg m).mul continuousOn_const))

/-- `lem:flat`. The transform of each lag coefficient is the same
finite angular transformation of the individual kernel transforms. -/
theorem lagCoeff_transform (hd : d ∈ Ioo (0:ℝ) 1) (hf : AnalyticOnNhd ℂ F (ball 0 1))
    (s L c : ℂ) (w : ℕ → ℝ → ℂ) (j : ℕ) (q ξ : ℝ) (hξ : ξ ∈ Icc 0 d) :
    (∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ) * lagCoeff F s L c w j ξ r) =
      act (entry s (L-ξ))
        (fun m => Laplace.LT (q/2) d (kernel_M F s (L-ξ) c m) * w m ξ) j := by
  refine transform_act hd.1.le _ _ _ _ _ ?_
  intro m
  exact (kernel_cont hd.2 hf s L c m).comp (f := fun r : ℝ => (ξ,r))
    (by fun_prop) (fun _ hr => ⟨hξ,hr⟩)

/-- `lem:flat`. A coefficient error is the triangular transformation
of the scalar kernel errors multiplied by the original weights. -/
theorem lag_remainder (hd : d ∈ Ioo (0:ℝ) 1) (hf : AnalyticOnNhd ℂ F (ball 0 1))
    (s L c c' : ℂ) (w : ℕ → ℝ → ℂ) (j : ℕ) (q ξ : ℝ) (hξ : ξ ∈ Icc 0 d) :
    B s (L-ξ) c' (fun m => w m ξ) j - B s (L-ξ) c (fun m => w m ξ) j -
      (∫ r in (0:ℝ)..d, (Real.exp (-q*r/2):ℂ) * lagCoeff F s L c w j ξ r) =
    act (entry s (L-ξ)) (fun m =>
      (M (s+m) ((L-ξ)*c'/2) - M (s+m) ((L-ξ)*c/2) -
        Laplace.LT (q/2) d (kernel_M F s (L-ξ) c m)) * w m ξ) j := by
  rw [lagCoeff_transform hd hf _ _ _ _ _ _ _ hξ]
  unfold B act
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end CLRT.Volterra
