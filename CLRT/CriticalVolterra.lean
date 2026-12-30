module

public import CLRT.CriticalVolterraData
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Solving the Volterra system on both sides of scale one at cutoff one. -/

@[expose] public section
noncomputable section
open Set Metric CLRT.Kummer
namespace CLRT.Volterra

variable {U : Set ℂ} {s F : ℂ → ℂ} {d R A ε ν : ℝ}

private theorem solution_critical {g : ℂ → ℝ → ℂ} {C J a H : ℝ}
    (h : Seed U F s g 1 d ν a H) (hs : CriticalBranch U s)
    (hp : Higher U F s 1 d ε C J) (he : 0 < ε) (hd : d ∈ Icc (0:ℝ) 1)
    (hR : d < R) (hA : 0 ≤ A) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) R))
    (hF : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ A)
    (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    Solution U F s (fun z => weights F (s z) z 1 (exponent ν z) (g z)) 1 d ν ε := by
  have hh : Family U (fun z => movingRows F (s z) z 1) (exponent ν) g d C (ε/2) a H :=
    { opened := hs.opened
      apos := h.apos
      exponent := analytic_exponent _ _
      seed := h.analytic
      point z hz := ⟨hp.cp,by positivity,h.apos,h.omega z hz,h.hpos.le,
        (h.cont z hz).continuousOn,h.bound z hz,movingRows_continuous hA hf hF hR
          (hp.left z hz) (hp.nonzero hz),hp.rows z hz⟩
      kernel _ _ _ _ _ hx _ ht z hz :=
        movingRows_curve hA hf hF (L := id) hR (hp.left z hz) (hp.nonzero hz)
          hx ht _ _ (hs.analytic z hz) analyticAt_id }
  have hne {z : ℂ} (hz : z ∈ U) {x : ℝ} (hx : x ∈ Icc 0 d) (n : ℕ) :
      diag (s z) (z-x) 1 n ≠ 0 := by
    rw [diag]
    split
    · exact one_ne_zero
    · exact hp.nonzero hz x hx n (Nat.pos_of_ne_zero ‹_›)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z hz n
    have hc : Continuous (fun x : ℝ => diag (s z) (z-x) 1 n) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (diag_joint n (s z,z-x,1)).continuousAt.comp
        (f := fun y : ℝ => (s z,z-y,(1:ℂ))) (by fun_prop)
    exact ((hh.point z hz).continuous_solve n).div hc.continuousOn (fun _ hx => hne hz hx n)
  · intro n x hx z hz
    have ha : AnalyticAt ℂ (fun w => diag (s w) (w-x) 1 n) z :=
      (diag_joint n (s z,z-x,1)).comp (f := fun w => (s w,w-x,(1:ℂ)))
        ((hs.analytic z hz).prod ((analyticAt_id.sub analyticAt_const).prod analyticAt_const))
    exact (hh.analytic_solve n hx z hz).div ha (hne hz hx n)
  · intro t ht n x hx
    have hh' := weights_real hr (s t).re t 1 (hp.left t ht)
      (exponent_real ν t) (h.real _ ht) n hx
    rw [hs.real_value ht,Complex.ofReal_one] at hh'
    exact hh'
  · intro z hz n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact (weights_seed (hh.point z hz) ⟨le_rfl,hd.1⟩).trans (h.one z hz)
    · simpa only [ite_eq_right hn.ne'] using weights_initial (hh.point z hz) hd.1 hn
  · have hj := zero_lt_one.trans_le hp.jp
    have hH := h.hpos
    refine ⟨J * H * 2 * Real.exp ((speed C a*d)^2/(2*ε)),by positivity,?_⟩
    exact fun z hz n x hx => weights_bound (hh.point z hz) hp.jp hx
      (hp.lower z hz x hx n) he (mul_le_of_le_one_right (by positivity) hd.2)
  · intro z hz n x hx
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have hz₀ : M (s z) (z*1/2) = 0 := by rw [mul_one,hs.zero z hz]
      exact equation_initial hz₀ (h.diagonal z hz) (hh.point z hz) hx (h.eqn z hz x hx)
    · exact weights_equation (hh.point z hz) hn hx (hp.nonzero hz x hx n hn)

/-- At limiting cutoff one, the full system in `eq:volterra` admits one
family of lag weights analytic through scale one. No finite-part integral
at angular exponents below minus one is asserted here. -/
theorem critical_volterra (hd : d ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (he : 0 < ε)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1)) (h₀ : F 0 = (ν:ℂ)*1/2)
    (hr : ∀ x ∈ Icc (0:ℝ) d, (F x).im = 0) :
    ∃ U s w, CriticalBranch U s ∧ Solution U F s w 1 d ν ε := by
  obtain ⟨R,hR,h₁⟩ := exists_between hd.2
  have hsub := closedBall_subset_ball h₁ (x := (0:ℂ))
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0
    (mem_closedBall_self (hd.1.trans hR).le))
  have hf' := hf.mono (ball_subset_closedBall.trans hsub)
  have hF := fun z hz => hA z (ball_subset_closedBall hz)
  obtain ⟨T,s,hs⟩ := critical_branch
  obtain ⟨V,C,J,hV,_,hp⟩ := hs.higher hd.2 hR ha hF he
  obtain ⟨U,g,H,hU,hu,h⟩ := hV.seed hd hR hν ha hf' hF h₀ hr
  exact ⟨U,s,_,hU,solution_critical h hU (hp.restrict hu) he (Ioo_subset_Icc_self hd)
    hR ha hf' hF hr⟩

end CLRT.Volterra
