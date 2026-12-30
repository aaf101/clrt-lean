module

public import CLRT.EigenFlow
public import CLRT.EigenBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral expansion of the limiting transform in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

open Scale
variable {M s t : ℝ} {F : ℝ → ℝ → ℝ} {f : ℂ × ℂ → ℂ}

theorem projected (hC : 0 < C) (a s : ℝ) (hc : Continuous (F s)) :
    ⟪(mem_H C hc).toLp (F s),base C a⟫ = coefficient C a F s := by
  rw [L2.inner_def,coefficient,intervalIntegral.integral_of_le hC.le,
    ← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ (show (∫ z, mode a z * F s z ∂law C) = _ from ?_)
  · apply integral_congr_ae
    filter_upwards [base_ae C a,(mem_H C hc).coeFn_toLp] with z hz he
    rw [hz,he]
    rfl
  · rw [integral_law]
    simp only [mul_assoc]


/-- On logarithmic time slices the coefficients of higher modes vanish.
Completeness and continuity reduce the solution to the principal mode
throughout the half interval, `eq:profile`. -/
theorem flow_profile (hC : 1 < C) (hp : FirstTwo C a b) (hm : M < 1+2*b)
    (h : Flow C M F) (h0 : F 0 0 = 1) (s : ℝ) (hx : x ∈ Icc 0 C) :
    F s x = exp ((-1/2-a)*s) * mode a x := by
  have hc := zero_lt_one.trans hC
  let B := ⟪base C a,base C a⟫
  have he (t : ℝ) : EqOn (F t) (fun y => (coefficient C a F t/B)*mode a y) (Icc 0 C) := by
    apply projection_continuous hc (h.space t).continuous
    rw [← projected hc a t (h.space t).continuous]
    apply projection hc hp.1
    intro u hu hn
    rw [projected hc u t (h.space t).continuous]
    exact coefficient_zero h hc hu (by linarith only [hm,hp.2.2.2.2 _ hu hn]) t
  have hz := he 0 (left_mem_Icc.mpr hc.le)
  simp only [h0,mode_zero,mul_one] at hz
  refine (he s hx).trans ?_
  dsimp only
  rw [coefficient_eq h hp.1,mul_div_assoc,← hz,mul_one]

private theorem half_profile (hC : 1 < C) (hp : FirstTwo C a b) (hm : M < 1+2*b)
    (h : Evolution M f) (hd : Dirichlet C f) (ht : 0 < t) (hx : x ∈ Icc 0 C) :
    f (t,x) = ((t^(-1/2-a) * weight x * mode a x : ℝ) : ℂ) := by
  have hz : logProfile f 0 0 = 1 := by simp [logProfile,Nuisance.realPart,h.normal]
  have hu := flow_profile hC hp hm (h.flow hd) hz (log t) hx
  rw [logProfile, exp_log ht] at hu
  rw [← h.realPDE.real t ht x]
  congr 1
  rw [rpow_def_of_pos ht,mul_comm (log t),mul_right_comm,← hu,weight,
    mul_right_comm (exp (x^2/2)),← exp_add,show x^2/2+ -(x^2)/2 = 0 by ring,
    exp_zero,one_mul]


/-- Appendix D.4, `eq:profile`. The spectral derivation gives the normalized
profile at every positive time on the whole interval. The mode has value one
at zero, so the multiplicative normalizer here equals one. -/
theorem profile (hC : 1 < C) (hp : FirstTwo C a b) (hm : M < 1+2*b)
    (h : Evolution M f) (hd : Dirichlet C f) (ht : 0 < t) (hx : |x| ≤ C) :
    f (t,x) = ((t^(-1/2-a) * weight x * mode a x : ℝ) : ℂ) := by
  rcases le_total 0 x with hx'|hx'
  · exact half_profile hC hp hm h hd ht ⟨hx',(le_abs_self x).trans hx⟩
  · rw [abs_of_nonpos hx'] at hx
    have he := half_profile (x := -x) hC hp hm h hd ht ⟨neg_nonneg.mpr hx',hx⟩
    rwa [Complex.ofReal_neg,h.even _ ht,mode_even,weight,neg_sq] at he

theorem spectral_step_of_gap (hC : 1 < C) (hp : FirstTwo C a b) (hm : M < 1+2*b) :
    SpectralStep C M := by
  intro f h hd
  have hu := zero_lt_one.trans hC
  refine ⟨a,1,mode a,hp.2.2.1,?_,hu,hp.1.1,one_ne_zero,
    fun x hx => principal_pos hp.1 hp.2.2.1 ⟨hx.1.le,hx.2⟩,hp.1.2,mode_left _,
    mode_diff _ _,fun x _ => mode_flux _ x,?_,?_⟩
  · simpa only [weight,mode_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,neg_zero,zero_div,exp_zero,mul_one,Complex.ofReal_ofNat,Complex.ofReal_zero]
      using profile hC hp hm h hd (by norm_num : (0:ℝ) < 4) (by simpa using hu.le : |(0:ℝ)| ≤ C)
  · have ho : IsOpen GaussianLimit.domain :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
    have hg := h.holomorphic.differentiableAt (ho.mem_nhds
      (show ((1,C) : ℂ × ℂ) ∈ GaussianLimit.domain by simp [GaussianLimit.domain]))
    exact hg.comp (C:ℂ) (show DifferentiableAt ℂ (fun z : ℂ => ((1,z) : ℂ × ℂ)) C by fun_prop)
  · intro x hx
    simpa only [one_rpow,weight,Complex.ofReal_one] using
      profile hC hp hm h hd one_pos (show |x| ≤ C from (abs_of_nonneg hx.1).trans_le hx.2)

/-- Appendix D.4: choose the dyadic exponent after the first two
eigenvalues and before considering the limit transform, `eq:fixed-scale`. -/
theorem spectral_step (hC : 1 < C) : ∃ M : ℝ, 3 < M ∧ SpectralStep C M := by
  obtain ⟨a,b,hp⟩ := first_two hC
  obtain ⟨M,hM,hm⟩ := exists_between (show 3 < 1 + 2*b by linarith only [hp.2.2.2.1])
  exact ⟨M,hM,spectral_step_of_gap hC hp hm⟩

end CLRT.Eigen

