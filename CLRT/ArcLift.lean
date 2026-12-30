module

public import CLRT.CalibrationArc
public import CLRT.MovingRoot
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter Metric Topology
open scoped ComplexConjugate
namespace CLRT.TrialArc

variable {n : ℕ} {α r R : ℝ} (A : TrialArc n α r R)

private theorem liftAux (hr : 0 < r) :
    ∃ g : unitInterval → ℂ, Continuous g ∧ ∀ t,
      ‖g t‖ ≤ r / 2 ∧ residual n α (A.z t) (A.b t) (g t) = 0 ∧
      deriv (residual n α (A.z t) (A.b t)) (g t) ≠ 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) r, residual n α (A.z t) (A.b t) w = 0 → w = g t := by
  have hc : Continuous (ellipsoid n) := continuous_iff_continuousAt.mpr
    (fun p => (ellipsoid_analytic n p).continuousAt)
  obtain ⟨g,hg,hs⟩ := MovingRoot.exists_branch (s := univ)
    (F := fun t => residual n α (A.z t) (A.b t)) (b := A.a) hr
    (fun t _ => A.ne t) (fun _ _ w _ => residual_differentiable _ _ _ _ w)
    (fun t _ => A.initial t) (fun t _ => A.linear t) A.ca.continuousOn
    (fun w _ => ((hc.comp (A.cz.prodMk (A.cb.mul continuous_const))).sub continuous_const).continuousOn)
  exact ⟨g,continuousOn_univ.mp hg, fun t => hs t (mem_univ _)⟩


/-- Appendix B.1, `lem:exact`. A continuous family of trial disks
produces a connected set of regular zeros. Uniqueness forces the
initial zero to be real. -/
theorem lift (hr : 0 < r) :
    ∃ w : ℂ, ‖w‖ ≤ ‖A.b 1‖ * Real.exp (r/4) ∧
      ∃ S : Set (ℂ × ℂ), IsPreconnected S ∧
      (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ((x:ℂ),(y:ℂ)) ∈ S) ∧
      (R * Complex.I,w) ∈ S ∧ ∀ p ∈ S,
      ellipsoid n p = 1 - α ∧ deriv (fun v => ellipsoid n (p.1,v)) p.2 ≠ 0 := by
  obtain ⟨g,hg,h⟩ := A.liftAux hr
  let f (t : unitInterval) := (A.z t, A.b t * Complex.exp (g t / 2))
  have hf : Continuous f := A.cz.prodMk (A.cb.mul (hg.div_const _).cexp)
  refine ⟨(f 1).2, ?_, range f, isPreconnected_range hf, ?_, ?_, ?_⟩
  · change ‖A.b 1 * Complex.exp (g 1 / 2)‖ ≤ _
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_div, Complex.norm_ofNat]
      linarith [(h 1).1])
  · obtain ⟨x,y,hx,hy,hz,hb⟩ := A.start
    have he : conj (g 0) = g 0 := by
      apply (h 0).2.2.2
      · rw [mem_closedBall_zero_iff, Complex.norm_conj]
        linarith [(h 0).1]
      · have h₀ := (h 0).2.1
        rw [hz,hb] at h₀ ⊢
        rw [residual_conj,h₀,map_zero]
    refine ⟨x,y * Real.exp ((g 0).re/2),hx,mul_pos hy (Real.exp_pos _),0,?_⟩
    simp only [f,hz,hb,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.conj_eq_iff_re.mp he]
  · exact ⟨1,Prod.ext A.stop rfl⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨sub_eq_zero.mp (h t).2.1,regular_of_residual n (h t).2.2.1⟩

end CLRT.TrialArc
