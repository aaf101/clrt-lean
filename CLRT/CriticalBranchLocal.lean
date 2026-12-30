module

public import CLRT.CriticalBranchSimple
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The real crossing of the Kummer zero at the limiting cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ComplexConjugate
namespace CLRT.Kummer

private def graph (p : ℂ × ℂ) := M p.2 (p.1/2)

private theorem graph_analytic : AnalyticAt ℂ graph (1,-1) :=
  (joint_analytic (-1,1/2)).comp_of_eq
    (analyticAt_snd.prod (analyticAt_fst.div analyticAt_const two_ne_zero)) (by norm_num)

private theorem graph_base : graph (1,-1) = 0 := by
  rw [graph,minus_one]
  norm_num

private theorem branch_slope {s : ℂ → ℂ} (hs : AnalyticAt ℂ s 1) (h₁ : s 1 = -1)
    (hz : ∀ᶠ z in 𝓝 (1:ℂ), graph (z,s z) = 0) : 0 < (deriv s 1).re := by
  let A := fderiv ℂ graph (1,-1)
  have hd : HasFDerivAt graph A (1,-1) := graph_analytic.differentiableAt.hasFDerivAt
  have hx : A (1,0) = -1 := by
    have h := hd.comp_hasDerivAt (1:ℂ)
      ((hasDerivAt_id' (1:ℂ)).prodMk (hasDerivAt_const (1:ℂ) (-1:ℂ)))
    have hm : graph ∘ (fun z : ℂ => (z,-1)) = fun z => 1-z := by
      funext z
      simp only [Function.comp_apply,graph,minus_one]
      ring
    rw [hm] at h
    exact h.unique ((hasDerivAt_id' (1:ℂ)).const_sub 1)
  have hy : 0 < (A (0,1)).re := by
    have h := hd.comp_hasDerivAt (-1:ℂ)
      ((hasDerivAt_const (-1:ℂ) (1:ℂ)).prodMk (hasDerivAt_id' (-1:ℂ)))
    rw [← h.deriv]
    exact critical_simple
  have ht : HasFDerivAt graph A (1,s 1) := by rw [h₁]; exact hd
  have hf := ht.comp_hasDerivAt (1:ℂ)
    ((hasDerivAt_id' (1:ℂ)).prodMk hs.differentiableAt.hasDerivAt)
  have he : A (1,deriv s 1) = 0 := by
    rw [← hf.deriv]
    exact (Filter.EventuallyEq.deriv_eq hz).trans (deriv_const _ _)
  rw [show ((1,deriv s 1):ℂ × ℂ) = (1,0) + deriv s 1 • ((0,1):ℂ × ℂ) by
      ext <;> simp,map_add,map_smul,smul_eq_mul,hx] at he
  have hne : A (0,1) ≠ 0 := fun he => hy.ne' (congrArg Complex.re he)
  have hi : deriv s 1 = (A (0,1))⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by linear_combination he))
  rw [hi,Complex.inv_re]
  exact div_pos hy (Complex.normSq_pos.mpr hne)

/-- Implicit graph through the terminating Kummer series. Reality follows
from local uniqueness under conjugation, including on the subcritical side. -/
theorem critical_local :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s 1 ∧ s 1 = -1 ∧ 0 < (deriv s 1).re ∧
      ∀ᶠ z in 𝓝 (1:ℂ), M (s z) (z/2) = 0 ∧ (z.im = 0 → (s z).im = 0) := by
  have hn : deriv (fun w => graph (1,w)) (-1) ≠ 0 :=
    fun he => critical_simple.ne' (congrArg Complex.re he)
  obtain ⟨s,ha,hb,he,hu⟩ := implicit_graph graph_analytic hn
  change s 1 = -1 at hb
  have hh : ∀ᶠ z in 𝓝 (1:ℂ), graph (z,s z) = 0 :=
    he.mono fun z hz => hz.trans graph_base
  have ht : Tendsto s (𝓝 (1:ℂ)) (𝓝 (-1:ℂ)) := hb ▸ ha.continuousAt.tendsto
  have ht' : Tendsto (fun z => conj (s z)) (𝓝 (1:ℂ)) (𝓝 (-1:ℂ)) := by
    simpa only [map_neg,map_one,Function.comp_def] using
      (Complex.continuous_conj.tendsto (-1:ℂ)).comp ht
  refine ⟨s,ha,hb,branch_slope ha hb hh,?_⟩
  filter_upwards [hh,(tendsto_id.prodMk_nhds ht').eventually hu] with z hz h
  refine ⟨hz,fun him => Complex.conj_eq_iff_im.mp (Eq.symm (h ?_))⟩
  rw [graph_base]
  change M (conj (s z)) (z/2) = 0
  have hzr : z/2 = ((z.re/2:ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    exact congrArg (fun x : ℂ => x/2) (Complex.ext rfl (him.trans (Complex.ofReal_im _).symm))
  rw [hzr,← conj_M,← hzr]
  exact (congrArg (fun x : ℂ => conj x) hz).trans (map_zero _)

end CLRT.Kummer
