module

public import CLRT.VolterraKernelJoint
public import CLRT.VolterraNormalized
public import CLRT.VolterraRowRegular
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Holomorphic dependence of the transport and the normalized and
unnormalized entries in `eq:volterra`. -/

@[expose] public section
noncomputable section
open Set Metric
namespace CLRT.Volterra
open Kummer

/-- `eq:volterra`. The entry before normalization by the diagonal multiplier. -/
def rawEntry (F : ℂ → ℂ) (s L c : ℂ) (n m : ℕ) (x t : ℂ) :=
  transport s (L-x) ((1-t)*x) m (n-m) * kernel_M F s (L-t*x) c m ((1-t)*x)

/-- The complex extension of the normalized row entries in `eq:volterra`. -/
def movingEntry (F : ℂ → ℂ) (s L c : ℂ) (n m : ℕ) (x t : ℂ) :=
  -rawEntry F s L c n m x t / diag s (L-t*x) c m

theorem movingRows_eq (F : ℂ → ℂ) (s L c : ℂ) (n m : ℕ) (x t : ℝ) :
    movingRows F s L c n m x t = movingEntry F s L c n m x t := by
  unfold movingRows movingEntry rawEntry column
  push_cast
  rw [neg_mul,← mul_div_assoc,neg_div]

private theorem ratio_slit {l L : ℂ} (hl : 0 < l.re) (hL : 0 < L.re) :
    l/L ∈ Complex.slitPlane := by
  have hn : L ≠ 0 := fun h => by simp [h] at hL
  rw [Complex.mem_slitPlane_iff]
  by_cases h : (l/L).im = 0
  · left
    have he := congrArg Complex.re (div_mul_cancel₀ l hn)
    rw [Complex.mul_re,h,zero_mul,sub_zero] at he
    exact pos_of_mul_pos_left (he.trans_gt hl) hL.le
  · exact Or.inr h

/-- `eq:transport`. Both scales in the right half-plane suffice for
analyticity of the principal complex power in the transport. -/
theorem transport_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s l r : E → ℂ} {z : E} (m j : ℕ) (hs : AnalyticAt ℂ s z)
    (hl : AnalyticAt ℂ l z) (hr : AnalyticAt ℂ r z)
    (hleft : 0 < (l z).re) (hright : 0 < (l z + r z).re) :
    AnalyticAt ℂ (fun w => transport (s w) (l w) (r w) m j) z := by
  have hn : l z + r z ≠ 0 := fun h => by simp [h] at hright
  have hq : AnalyticAt ℂ (fun w => l w / (l w + r w)) z := hl.div (hl.add hr) hn
  have hp : AnalyticAt ℂ (fun w => s w + m) z := hs.add analyticAt_const
  have hb : AnalyticAt ℂ (fun w => binom (s w) m j) z := by
    have ha : AnalyticAt ℂ (fun w => s w + m + 1/2) z := hp.add analyticAt_const
    exact (((ascPochhammer ℂ j).differentiable.analyticAt _).comp ha).div_const
  exact ((hq.cpow hp (ratio_slit hleft hright)).mul hb).mul
    ((hr.neg.div (hl.add hr) hn).pow j)

theorem transport_joint (m j : ℕ) {p : ℂ × ℂ × ℂ} (hleft : 0 < p.2.1.re)
    (hright : 0 < (p.2.1 + p.2.2).re) :
    AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => transport w.1 w.2.1 w.2.2 m j) p :=
  transport_curve m j analyticAt_fst (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_snd.comp analyticAt_snd) hleft hright

theorem diag_joint (m : ℕ) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => diag w.1 w.2.1 w.2.2 m) p := by
  by_cases hm : m = 0
  · simp only [diag,hm,ite_true]
    exact analyticAt_const
  · have he : (fun w : ℂ × ℂ × ℂ => diag w.1 w.2.1 w.2.2 m) =
        (fun w => taylorM w.1 w.2.1 w.2.2 m 0) := by
      ext
      simp [diag,taylorM,hm]
    rw [he]
    exact taylorM_joint _ _ _

variable {F : ℂ → ℂ} {C R : ℝ} {s L x t : ℂ → ℂ} {z : ℂ}

/-- `eq:volterra`. Holomorphic dependence of the raw entry on all moving
parameters, provided the lag is interior and the scales stay in the right half-plane. -/
theorem rawEntry_curve (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (c : ℂ) (n m : ℕ)
    (hs : AnalyticAt ℂ s z) (hL : AnalyticAt ℂ L z)
    (hx : AnalyticAt ℂ x z) (ht : AnalyticAt ℂ t z)
    (hlag : (1-t z)*x z ∈ ball (0:ℂ) R)
    (hleft : 0 < (L z-x z).re) (hright : 0 < (L z-t z*x z).re) :
    AnalyticAt ℂ (fun w => rawEntry F (s w) (L w) c n m (x w) (t w)) z := by
  have hl : AnalyticAt ℂ (fun w => L w - x w) z := hL.sub hx
  have hu : AnalyticAt ℂ (fun w => L w - t w*x w) z := hL.sub (ht.mul hx)
  have hr : AnalyticAt ℂ (fun w => (1-t w)*x w) z := (analyticAt_const.sub ht).mul hx
  have hp : 0 < (L z - x z + (1 - t z) * x z).re := by
    rw [show L z - x z + (1 - t z) * x z = L z - t z*x z by ring]
    exact hright
  exact (transport_curve m (n-m) hs hl hr hleft hp).mul
    (kernel_M_curve hC hf hF m hs hu analyticAt_const hr hlag)

/-- `eq:volterra`. Normalization preserves analyticity wherever its diagonal
entry is nonzero. At m = 0 the diagonal used for normalization is one. -/
theorem movingEntry_curve (hC : 0 ≤ C) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ C) (c : ℂ) (n m : ℕ)
    (hs : AnalyticAt ℂ s z) (hL : AnalyticAt ℂ L z)
    (hx : AnalyticAt ℂ x z) (ht : AnalyticAt ℂ t z)
    (hlag : (1-t z)*x z ∈ ball (0:ℂ) R)
    (hleft : 0 < (L z-x z).re) (hright : 0 < (L z-t z*x z).re)
    (hn : diag (s z) (L z-t z*x z) c m ≠ 0) :
    AnalyticAt ℂ (fun w => movingEntry F (s w) (L w) c n m (x w) (t w)) z := by
  have hu : AnalyticAt ℂ (fun w => L w - t w*x w) z := hL.sub (ht.mul hx)
  have hd : AnalyticAt ℂ (fun w => diag (s w) (L w - t w*x w) c m) z :=
    (diag_joint m _).comp (hs.prod (hu.prod analyticAt_const))
  exact (rawEntry_curve hC hf hF c n m hs hL hx ht hlag hleft hright).neg.div hd hn

end CLRT.Volterra
