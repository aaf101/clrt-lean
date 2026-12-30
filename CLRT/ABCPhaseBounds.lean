module

public import CLRT.ABCPhaseDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative phases and the Gaussian exponential envelope for `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace CLRT.ABC

variable {q y d v x S : ℝ} {l : ℂ}

private theorem sqrt_amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (a+b)/2 := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),Real.sq_sqrt ha,Real.sq_sqrt hb]

/-- Both real phases lie between zero and half the squared column norm. -/
theorem phase_bounds (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-1:ℝ) 1) : phase q y d v x ∈ Icc (0:ℝ) ((q+y+d)/2) := by
  have hv' := sub_nonneg.mpr hv.2
  have hr := Real.sqrt_nonneg (v*(1-v)*q*y)
  unfold phase
  constructor
  · have h := sqrt_amgm (mul_nonneg hv' hq) (mul_nonneg hv.1 hy)
    rw [show (1-v)*q*(v*y) = v*(1-v)*q*y by ring] at h
    linarith only [h,mul_nonneg hv.1 hd,mul_le_mul_of_nonneg_right hx.1 hr]
  · have h := sqrt_amgm (mul_nonneg hv.1 hq) (mul_nonneg hv' hy)
    rw [show v*q*((1-v)*y) = v*(1-v)*q*y by ring] at h
    linarith only [h,mul_nonneg hv' hd,mul_le_mul_of_nonneg_right hx.2 hr]

theorem symmPhase_eq (l : ℂ) (q y d v x : ℝ) :
    symmPhase l q y d v x = Complex.exp (l*↑(((1-v)*q+v*(y+d))/2)) *
      Complex.cosh (l*↑(Real.sqrt (v*(1-v)*q*y))*x) := by
  simp only [symmPhase, phase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_add, Complex.exp_add, Complex.cosh]
  ring_nf

theorem J_eq (l : ℂ) (q y d v : ℝ) : J l q y d v = symmPhase l q y d v 1 := by
  rw [symmPhase_eq, Complex.ofReal_one, mul_one, J]

theorem norm_symmPhase_le (hl : 0 ≤ l.re) (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖symmPhase l q y d v x‖ ≤ Real.exp (l.re*(q+y+d)/2) := by
  have hb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ‖Complex.exp (l * ↑(phase q y d v t))‖ ≤ Real.exp (l.re*(q+y+d)/2) := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,mul_div_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (phase_bounds hq hy hd hv ht).2 hl)
  rw [symmPhase,norm_div,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((norm_add_le _ _).trans ?_)
  have hx' : -x ∈ Icc (-1:ℝ) 1 := ⟨neg_le_neg hx.2,neg_le.mp hx.1⟩
  linarith only [hb x hx,hb (-x) hx']

theorem norm_J_le (hl : 0 ≤ l.re) (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hv : v ∈ Icc (0:ℝ) 1) : ‖J l q y d v‖ ≤ Real.exp (l.re*(q+y+d)/2) := by
  rw [J_eq]
  exact norm_symmPhase_le hl hq hy hd hv (by norm_num)

theorem norm_integral_symmPhase_le (hl : 0 ≤ l.re) (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hv : v ∈ Icc (0:ℝ) 1) :
    ‖∫ x in (0:ℝ)..1, symmPhase l q y d v x‖ ≤ Real.exp (l.re*(q+y+d)/2) := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := symmPhase l q y d v)
    (C := Real.exp (l.re*(q+y+d)/2)) (by
      rw [uIoc_of_le zero_le_one]
      intro x hx
      exact norm_symmPhase_le hl hq hy hd hv ⟨by linarith [hx.1],hx.2⟩)

theorem norm_slope_le (hl : 0 ≤ l.re) (hS : ‖l‖ ≤ S)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 ≤ d) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖slope l q y d v‖ ≤ v/2 * (S+q*S^2) * Real.exp (l.re*(q+y+d)/2) := by
  have hS' := (norm_nonneg l).trans hS
  have h₀ := hv.1
  have hv' := sub_nonneg.mpr hv.2
  rw [slope,norm_mul,norm_div,Complex.norm_two,Complex.norm_of_nonneg h₀,mul_assoc (v/2)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg hv',Complex.norm_of_nonneg hq,add_mul]
  refine add_le_add (mul_le_mul hS (norm_J_le hl hq hy hd hv) (norm_nonneg _) hS') ?_
  exact mul_le_mul (mul_le_mul (mul_le_of_le_one_left hq (sub_le_self _ h₀))
    (pow_le_pow_left₀ (norm_nonneg _) hS _) (by positivity) hq)
    (norm_integral_symmPhase_le hl hq hy hd hv) (norm_nonneg _) (by positivity)

end CLRT.ABC
