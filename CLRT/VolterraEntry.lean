module

public import CLRT.VolterraEntryAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Continuity and parameter dependence of the entries in `eq:volterra`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Volterra
open Kummer

variable {F : ℂ → ℂ} {C R d : ℝ} {s L c : ℂ}

/-- Joint continuity of the raw entry in the three parameters and both
complex arguments on its natural open domain in `eq:volterra`. -/
theorem rawEntry_joint (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (n m : ℕ)
    {E : Type*} [TopologicalSpace E] {s L c x t : E → ℂ} {z : E}
    (hs : ContinuousAt s z) (hL : ContinuousAt L z) (hc : ContinuousAt c z)
    (hx : ContinuousAt x z) (ht : ContinuousAt t z)
    (hlag : (1-t z)*x z ∈ ball (0:ℂ) R)
    (hleft : 0 < (L z-x z).re) (hright : 0 < (L z-t z*x z).re) :
    ContinuousAt (fun w => rawEntry F (s w) (L w) (c w) n m (x w) (t w)) z := by
  have hu : ContinuousAt (fun w => L w - t w*x w) z := hL.sub (ht.mul hx)
  have hl : ContinuousAt (fun w => L w - x w) z := hL.sub hx
  have hr : ContinuousAt (fun w => (1-t w)*x w) z := (continuousAt_const.sub ht).mul hx
  have hp : 0 < (L z - x z + (1 - t z) * x z).re := by
    rw [show L z - x z + (1 - t z) * x z = L z - t z*x z by ring]
    exact hright
  have htr := transport_joint m (n-m) (p := (s z,L z-x z,(1-t z)*x z)) hleft hp
  let D := {p : ℂ × ℂ × ℂ × ℂ | p.2.2.2 ∈ ball (0:ℂ) R}
  have hD : IsOpen D := isOpen_ball.preimage
    (show Continuous (fun p : ℂ × ℂ × ℂ × ℂ => p.2.2.2) by fun_prop)
  have hi : (s z,L z-t z*x z,c z,(1-t z)*x z) ∈ D := hlag
  have hk := (kernel_M_joint_continuous hC hf hF m).continuousAt (hD.mem_nhds hi)
  exact (htr.continuousAt.comp (f := fun w => (s w,L w-x w,(1-t w)*x w))
    (hs.prodMk_nhds (hl.prodMk_nhds hr))).mul
    (hk.comp (f := fun w => (s w,L w-t w*x w,c w,(1-t w)*x w))
      (hs.prodMk_nhds (hu.prodMk_nhds (hc.prodMk_nhds hr))))

theorem rawEntry_continuousAt (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (c : ℂ) (n m : ℕ)
    {p : ℂ × ℂ × ℂ × ℂ}
    (hlag : (1-p.2.2.2)*p.2.2.1 ∈ ball (0:ℂ) R)
    (hleft : 0 < (p.2.1-p.2.2.1).re) (hright : 0 < (p.2.1-p.2.2.2*p.2.2.1).re) :
    ContinuousAt (fun q : ℂ × ℂ × ℂ × ℂ =>
      rawEntry F q.1 q.2.1 c n m q.2.2.1 q.2.2.2) p :=
  rawEntry_joint hC hf hF n m (by fun_prop) (by fun_prop) continuousAt_const
    (by fun_prop) (by fun_prop) hlag hleft hright

theorem movingEntry_joint (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (n m : ℕ)
    {E : Type*} [TopologicalSpace E] {s L c x t : E → ℂ} {z : E}
    (hs : ContinuousAt s z) (hL : ContinuousAt L z) (hc : ContinuousAt c z)
    (hx : ContinuousAt x z) (ht : ContinuousAt t z)
    (hlag : (1-t z)*x z ∈ ball (0:ℂ) R)
    (hleft : 0 < (L z-x z).re) (hright : 0 < (L z-t z*x z).re)
    (hn : diag (s z) (L z-t z*x z) (c z) m ≠ 0) :
    ContinuousAt (fun w => movingEntry F (s w) (L w) (c w) n m (x w) (t w)) z := by
  have hu : ContinuousAt (fun w => L w - t w*x w) z := hL.sub (ht.mul hx)
  have hd : ContinuousAt (fun w => diag (s w) (L w-t w*x w) (c w) m) z :=
    (diag_joint m _).continuousAt.comp (f := fun w => (s w,L w-t w*x w,c w))
      (hs.prodMk_nhds (hu.prodMk_nhds hc))
  exact (rawEntry_joint hC hf hF n m hs hL hc hx ht hlag hleft hright).neg.div hd hn

theorem entry_geometry (hd : d < R) (hL : d < L.re)
    {x t : ℝ} (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-(t:ℂ)) * (x:ℂ) ∈ ball (0:ℂ) R ∧
    0 < (L-x).re ∧ 0 < (L-(t:ℂ)*x).re := by
  have hr := scaled_mem hx (show 1-t ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩)
  refine ⟨?_,?_,?_⟩
  · rw [mem_ball,dist_zero_right,show (1-(t:ℂ))*(x:ℂ) = ↑((1-t)*x) by push_cast; rfl,
      Complex.norm_of_nonneg hr.1]
    exact hr.2.trans_lt hd
  · rw [Complex.sub_re,Complex.ofReal_re]
    exact sub_pos.mpr (hx.2.trans_lt hL)
  · rw [← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
    exact sub_pos.mpr ((scaled_mem hx ht).2.trans_lt hL)

theorem diag_ne
    (hn : ∀ y ∈ Icc (0:ℝ) d, ∀ m : ℕ, 1 ≤ m → M (s+m) ((L-y)*c/2) ≠ 0)
    {x t : ℝ} (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) :
    diag s (L-(t:ℂ)*x) c m ≠ 0 := by
  rw [← Complex.ofReal_mul,diag]
  split
  · exact one_ne_zero
  · next h => exact hn _ (scaled_mem hx ht) m (Nat.one_le_iff_ne_zero.mpr h)

/-- `eq:volterra`. Joint continuity of the unnormalized multiplier on the
whole real rectangle, including t = 0 and the zero lag. -/
theorem rawEntry_continuous (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (hd : d < R) (hL : d < L.re)
    (s c : ℂ) (n m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => rawEntry F s L c n m p.1 p.2)
      (Icc 0 d ×ˢ Icc (0:ℝ) 1) := by
  intro p hp
  obtain ⟨hr,hl,hu⟩ := entry_geometry hd hL hp.1 hp.2
  exact (rawEntry_joint hC hf hF n m (s := fun _ => s) (L := fun _ => L)
    (c := fun _ => c) (x := fun p : ℝ × ℝ => (p.1:ℂ)) (t := fun p => (p.2:ℂ))
    continuousAt_const continuousAt_const continuousAt_const
    (by fun_prop) (by fun_prop) hr hl hu).continuousWithinAt

/-- `eq:volterra`. All positive columns may be divided by their diagonal
under the stated Kummer nonvanishing condition. -/
theorem movingRows_continuous (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (hd : d < R) (hL : d < L.re)
    (hn : ∀ y ∈ Icc (0:ℝ) d, ∀ m : ℕ, 1 ≤ m → M (s+m) ((L-y)*c/2) ≠ 0) :
    RowContinuous (movingRows F s L c) d := by
  intro n m _ p hp
  obtain ⟨hr,hl,hu⟩ := entry_geometry hd hL hp.1 hp.2
  have he : Function.uncurry (movingRows F s L c n m) =
      fun q : ℝ × ℝ => movingEntry F s L c n m q.1 q.2 :=
    funext fun _ => movingRows_eq _ _ _ _ _ _ _ _
  rw [he]
  exact (movingEntry_joint hC hf hF n m (s := fun _ => s) (L := fun _ => L)
    (c := fun _ => c) (x := fun p : ℝ × ℝ => (p.1:ℂ)) (t := fun p => (p.2:ℂ))
    continuousAt_const continuousAt_const continuousAt_const
    (by fun_prop) (by fun_prop) hr hl hu (diag_ne hn hp.1 hp.2 m)).continuousWithinAt

/-- `eq:volterra`. Analyticity of each normalized row along the parameter
curves, with fixed real integration coordinates. -/
theorem movingRows_curve (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) {s L : ℂ → ℂ} {z : ℂ}
    (hd : d < R) (hL : d < (L z).re)
    (hn : ∀ y ∈ Icc (0:ℝ) d, ∀ m : ℕ, 1 ≤ m → M (s z+m) ((L z-y)*c/2) ≠ 0)
    {x t : ℝ} (hx : x ∈ Icc 0 d) (ht : t ∈ Icc (0:ℝ) 1)
    (n m : ℕ) (hs : AnalyticAt ℂ s z) (hA : AnalyticAt ℂ L z) :
    AnalyticAt ℂ (fun w => movingRows F (s w) (L w) c n m x t) z := by
  obtain ⟨hr,hl,hu⟩ := entry_geometry hd hL hx ht
  simp_rw [movingRows_eq]
  exact movingEntry_curve hC hf hF c n m hs hA analyticAt_const analyticAt_const
    hr hl hu (diag_ne hn hx ht m)

end CLRT.Volterra
