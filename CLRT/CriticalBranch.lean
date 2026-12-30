module

public import CLRT.CriticalBranchLocal
public import CLRT.VolterraDomain
import Mathlib.Tactic.Linarith

/-! A local parameter chart across the endpoint of `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric CLRT.Kummer
namespace CLRT.Volterra

/-- The critical branch crosses the lower edge of the integrable strip.
The quotient (s(z)+1)/(z−1) has a positive real part on this neighborhood. -/
structure CriticalBranch (U : Set ℂ) (s : ℂ → ℂ) : Prop where
  opened : IsOpen U
  contains : (1:ℂ) ∈ U
  analytic : AnalyticOnNhd ℂ s U
  strip : ∀ z ∈ U, (s z).re ∈ Ioo (-3/2:ℝ) 0
  zero : ∀ z ∈ U, M (s z) (z/2) = 0
  small : ∀ z ∈ U, ‖s z + 1/2‖ < 1
  real : ∀ t : ℝ, (t:ℂ) ∈ U → (s t).im = 0
  base : s 1 = -1
  quotient : ∀ z ∈ U, 0 < (dslope s 1 z).re

variable {U W : Set ℂ} {s : ℂ → ℂ}

theorem CriticalBranch.slope (h : CriticalBranch U s) : 0 < (deriv s 1).re := by
  rw [← dslope_same]
  exact h.quotient 1 h.contains

theorem CriticalBranch.rising (h : CriticalBranch U s) (t : ℝ) (ht : (t:ℂ) ∈ U)
    (ht' : 1 < t) : -1 < (s t).re := by
  have hd := congrArg Complex.re (sub_smul_dslope s 1 t)
  simp only [smul_eq_mul,Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.sub_im,Complex.one_im,Complex.ofReal_im,sub_zero,zero_mul,h.base,Complex.neg_re] at hd
  linarith only [hd,mul_pos (sub_pos.mpr ht') (h.quotient t ht)]

theorem CriticalBranch.real_value (h : CriticalBranch U s) {t : ℝ} (ht : (t:ℂ) ∈ U) :
    ((s t).re:ℂ) = s t :=
  Complex.ext rfl (by simp [h.real _ ht])

theorem CriticalBranch.restrict (h : CriticalBranch U s) (ho : IsOpen W)
    (hi : (1:ℂ) ∈ W) (hs : W ⊆ U) : CriticalBranch W s :=
  ⟨ho,hi,h.analytic.mono hs,fun z hz => h.strip z (hs hz),fun z hz => h.zero z (hs hz),
    fun z hz => h.small z (hs hz),fun t ht => h.real t (hs ht),h.base,
    fun z hz => h.quotient z (hs hz)⟩

/-- At cutoff one there is an analytic branch on both sides of scale one. -/
theorem critical_branch : ∃ U s, CriticalBranch U s := by
  obtain ⟨s,ha,hb,hd,hz⟩ := critical_local
  have hs : (s 1).re ∈ Ioo (-3/2:ℝ) 0 := by rw [hb]; norm_num
  have ht : ‖s 1 + 1/2‖ < 1 := by
    rw [hb,show (-1+1/2:ℂ) = -((1:ℂ)/2) by ring]
    norm_num
  have h₁ := (Complex.continuous_re.continuousAt.comp ha.continuousAt).eventually
    (isOpen_Ioo.mem_nhds hs)
  have h₂ := (ha.continuousAt.tendsto.add_const (1/2:ℂ)).norm.eventually (gt_mem_nhds ht)
  have h₃ : ∀ᶠ z in 𝓝 (1:ℂ), 0 < (dslope s 1 z).re :=
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_dslope_same.mpr ha.differentiableAt)).eventually
      (lt_mem_nhds (by rw [Function.comp_apply,dslope_same];exact hd))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (h₁.and (hz.and (h₂.and h₃))))
  exact ⟨ball 1 r,s,isOpen_ball,mem_ball_self hr,fun _ hi => (h hi).1,
    fun _ hi => (h hi).2.1,fun _ hi => (h hi).2.2.1.1,fun _ hi => (h hi).2.2.2.1,
    fun _ hi => (h hi).2.2.1.2 (Complex.ofReal_im _),hb,fun _ hi => (h hi).2.2.2.2⟩

end CLRT.Volterra
