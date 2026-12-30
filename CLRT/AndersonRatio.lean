module

public import CLRT.AndersonLikelihood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation of likelihood ratios at the CLRT boundary in `sec:fixedR`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Anderson
open Real Conditional

variable {n k : ℕ} {x q z c s t R α : ℝ}

private theorem integrand_cont (j : Fin k) (R l s : ℝ) : Continuous (integrand j R l s) := by
  have hf := Favor.transform_cont j
  unfold integrand
  fun_prop

private theorem transform_pos (j : Fin k) (v : ℝ) : 0 < sphereF j v := by
  rcases le_total 0 v with h|h
  · exact sphereF_pos j h
  simpa only [sphereF,sqrt_eq_zero_of_nonpos h,zero_mul,exp_zero,integral_const,probReal_univ,
    one_smul] using (zero_lt_one : (0:ℝ) < 1)

theorem alternative_pos (j : Fin k) (R l s : ℝ) : 0 < alternative j R l s :=
  div_pos (intervalIntegral.intervalIntegral_pos_of_pos
    ((integrand_cont j R l s).intervalIntegrable _ _) (fun _ => transform_pos j _)
      (by positivity)) (by positivity)


private theorem alternative_cont (j : Fin k) (R : ℝ) :
    Continuous (Function.uncurry (alternative j R)) := by
  have hf := Favor.transform_cont j
  have hg : Continuous (fun p : (ℝ × ℝ) × ℝ => integrand j R p.1.1 p.1.2 p.2) := by
    unfold integrand; fun_prop
  have he := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (p : ℝ × ℝ) θ => integrand j R p.1 p.2 θ) hg
    (isCompact_Icc (a := 0) (b := 2*π))
  simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (show 0 ≤ 2*π by positivity)] at he
  exact he.div_const _

theorem ratio_cont (j : Fin k) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => ratio j R p.1 p.2.1 p.2.2) := by
  have he := alternative_cont j R
  have hg : Continuous (fun p : ℝ × ℝ × ℝ =>
      (gramPlus p.1 p.2.1 p.2.2,gramMinus p.1 p.2.1 p.2.2)) := by
    unfold gramMinus gramPlus; fun_prop
  exact ((Favor.transform_cont j).comp (continuous_const.mul
    (continuous_fst.comp continuous_snd))).div (he.comp hg)
      (fun _ => (alternative_pos j _ _ _).ne')


theorem alternative_strict (j : Fin k) (hR : 0 < R) (x : ℝ) :
    StrictMonoOn (alternative j R x) (Ici 0) := by
  intro s hs t _ hst
  unfold alternative
  apply div_lt_div_of_pos_right _ (by positivity)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (integrand_cont j R x s).continuousOn
    (integrand_cont j R x t).continuousOn ?_ ?_
  · intro θ _
    apply sphereF_monotone
    gcongr
  · refine ⟨π/2,⟨by positivity,by linarith only [pi_pos]⟩,?_⟩
    simp only [integrand,cos_pi_div_two,sin_pi_div_two,one_pow,mul_one,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
    have hs' : 0 ≤ s := hs
    exact Plug.sphere_strict j (mul_nonneg (sq_nonneg _) hs')
      (mul_nonneg (sq_nonneg _) (hs'.trans hst.le)) (mul_lt_mul_of_pos_left hst (by positivity))

theorem boundary_roots (hc : 0 < c) (hs : s ∈ Ioo 0 q) :
    gramPlus (c+s) q (√(c*(q-s))) = q+c ∧
      gramMinus (c+s) q (√(c*(q-s))) = s := by
  have h : gramPlus (c+s) q (√(c*(q-s))) = q+c := by
    rw [gramPlus,sq_sqrt (mul_nonneg hc.le (sub_nonneg.mpr hs.2.le)),
      show (c+s-q)^2+4*(c*(q-s)) = (q+c-s)^2 by ring,
      sqrt_sq (by linarith only [hc,hs.2])]
    ring
  exact ⟨h,by rw [gramMinus,h]; ring⟩


/-- Appendix `sec:fixedR`. For every fixed positive q the likelihood ratio
decreases as the smaller Gram eigenvalue runs along the CLRT boundary. -/
theorem ratio_boundary (j : Fin k) (hR : 0 < R) (hc : 0 < c) (q : ℝ) :
    StrictAntiOn (fun s => ratio j R (c+s) q (√(c*(q-s)))) (Ioo 0 q) := by
  intro s hs t ht hst
  simp only [ratio,(boundary_roots hc hs).1,(boundary_roots hc hs).2,
    (boundary_roots hc ht).1,(boundary_roots hc ht).2]
  exact div_lt_div_of_pos_left (transform_pos j _) (alternative_pos j _ _ _)
    (alternative_strict j hR _ hs.1.le ht.1.le hst)

theorem boundary_interior (hc : 0 < c) (hs : s ∈ Ioo 0 q) :
    (√(c*(q-s)))^2 < (c+s)*q := by
  rw [sq_sqrt (mul_nonneg hc.le (sub_nonneg.mpr hs.2.le))]
  linarith only [mul_pos hs.1 (add_pos hc (hs.1.trans hs.2))]

end CLRT.Anderson

