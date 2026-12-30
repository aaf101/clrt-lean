module

public import CLRT.SaddleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}


def kernel (p a : ℂ → ℂ) (P : ℝ) (z : ℂ) := a z * Complex.exp (P*p z)

namespace Node
variable (D : Node b r M)

def normalized :=
  (D.ρ:ℂ)^D.j * coeff (kernel D.p D.a D.P) D.x D.j /
    Complex.exp (D.P * D.p D.base)

private def integrator (θ : ℝ) :=
  deriv (circleMap D.x D.ρ) θ •
    ((1/(circleMap D.x D.ρ θ-D.x)^(D.j+1)) •
      kernel D.p D.a D.P (circleMap D.x D.ρ θ))

private theorem integrator_periodic : Function.Periodic D.integrator (2*Real.pi) := by
  intro θ
  simp only [integrator,deriv_circleMap,periodic_circleMap _ _ _]

theorem integrand_formula (θ : ℝ) :
    D.integrand θ = Complex.exp (D.P * D.p (D.point θ)) /
      Complex.exp (D.P * D.p D.base) / unit θ^D.j * (D.a (D.point θ) / D.a D.base) := by
  rw [integrand,H,Complex.exp_sub,mul_sub,Complex.exp_sub,mul_assoc (D.j:ℂ),
    Complex.exp_natCast_mul]
  rfl

private theorem integrator_eq (θ : ℝ) :
    D.integrator θ =
      (Complex.I / (D.ρ:ℂ)^D.j * Complex.exp (D.P * D.p D.base) * D.a D.base) *
        D.integrand θ := by
  have hc : circleMap 0 D.ρ θ = (D.ρ:ℂ)*unit θ := by simp [circleMap,unit]
  have hρ : (D.ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.radius.ne'
  have hu : unit θ ≠ 0 := Complex.exp_ne_zero _
  have hp := Complex.exp_ne_zero (D.P * D.p D.base)
  have ha := D.amp_ne
  rw [integrator,deriv_circleMap,hc,show circleMap D.x D.ρ θ = D.point θ from rfl,
    smul_eq_mul,smul_eq_mul,D.integrand_formula,kernel]
  rw [show D.point θ-D.x = (D.ρ:ℂ)*unit θ by rw [point,add_sub_cancel_left],
    pow_succ,mul_pow]
  field_simp

private theorem integrated :
    (∫ θ in -Real.pi..Real.pi, D.integrator θ) =
      2 * Real.pi * Complex.I * coeff (kernel D.p D.a D.P) D.x D.j := by
  have hsub : closedBall (D.x:ℂ) D.ρ ⊆ closedBall (D.x:ℂ) (2*r) :=
    closedBall_subset_closedBall (by linarith only [D.small',D.h.radius])
  have hd : DifferentiableOn ℂ (kernel D.p D.a D.P) (closedBall (D.x:ℂ) D.ρ) := by
    intro z hz
    exact ((D.h.amplitude z (hsub hz)).mul
      ((analyticAt_const.mul (D.h.phase z (hsub hz))).cexp)).differentiableAt.differentiableWithinAt
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul D.radius D.j
  have ht := D.integrator_periodic.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add,show -Real.pi+2*Real.pi = Real.pi by ring] at ht
  rw [ht]
  unfold circleIntegral at hc
  refine hc.trans ?_
  rw [coeff,smul_eq_mul]
  ring

theorem cauchy :
    (∫ θ in -Real.pi..Real.pi, D.integrand θ) =
      2 * Real.pi * D.normalized / D.a D.base := by
  have hh := D.integrated
  simp only [D.integrator_eq,intervalIntegral.integral_const_mul] at hh
  have hρ : (D.ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.radius.ne'
  have hu := Complex.I_ne_zero
  have hp := Complex.exp_ne_zero (D.P * D.p D.base)
  have ha := D.amp_ne
  unfold normalized
  field_simp at hh ⊢
  exact hh

theorem scaled_formula :
    (Real.sqrt (2*Real.pi*D.B):ℂ) * D.normalized - D.a D.base =
      ((∫ t, D.rescaled t) / (Real.sqrt (2*Real.pi):ℂ) - 1) * D.a D.base := by
  have hπ := Real.pi_pos
  have hs : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by positivity
  have hh : (Real.sqrt (2*Real.pi):ℂ)^2 = 2*Real.pi := by
    simpa using congrArg Complex.ofReal (Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi))
  have ha := D.amp_ne
  rw [D.rescale,D.cauchy,Real.sqrt_mul (by positivity),
    Complex.ofReal_mul,sub_mul,one_mul]
  congr 1
  field_simp
  linear_combination (Real.sqrt D.B:ℂ)*D.normalized * hh

theorem scale_real :
    Complex.exp (D.P*D.p D.base) = (Real.exp (D.P*(D.p D.base).re):ℂ) := by
  rw [Complex.ofReal_exp,Complex.ofReal_mul,
    show ((D.p D.base).re:ℂ) = D.p D.base from
      Complex.ext rfl (D.h.real _ (ball_subset_closedBall D.inner)).1.symm]

theorem coeff_pos (h : 0 < ((Real.sqrt (2*Real.pi*D.B):ℂ) * D.normalized).re) :
    0 < (coeff (kernel D.p D.a D.P) D.x D.j).re := by
  rw [normalized,scale_real,Complex.re_ofReal_mul,Complex.div_ofReal_re,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul] at h
  exact pos_of_mul_pos_right
    ((div_pos_iff_of_pos_right (Real.exp_pos _)).mp (pos_of_mul_pos_right h (Real.sqrt_nonneg _)))
    (pow_nonneg D.radius.le _)

end Node

/-- The saddle-point equivalent in `lem:singularity`. Multiplying the
coefficient, after removal of the exponential and radius factors, by
√(2π B) leaves the amplitude at the saddle plus a uniform o(1). -/
theorem saddle_limit (b r M : ℝ) :
    Tendsto (fun D : Node b r M =>
      (Real.sqrt (2*Real.pi*D.B):ℂ)*D.normalized - D.a D.base)
      (largeOrder b r M) (𝓝 0) := by
  have hπ := Real.pi_pos
  have hs : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by positivity
  have ht := ((integral_limit b r M).div_const (Real.sqrt (2*Real.pi):ℂ)).sub_const 1
  rw [div_self hs,sub_self] at ht
  simp_rw [Node.scaled_formula]
  exact ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := M)
    (Eventually.of_forall fun D => D.h.a_bd _ (ball_subset_closedBall D.inner)))

theorem large_positive (hb : 0 < b) (r M : ℝ) :
    ∃ j₀ : ℕ, ∀ D : Node b r M, j₀ ≤ D.j →
      0 < (coeff (kernel D.p D.a D.P) D.x D.j).re := by
  have he : ∀ᶠ D : Node b r M in largeOrder b r M,
      0 < (coeff (kernel D.p D.a D.P) D.x D.j).re := by
    have hh := (saddle_limit b r M).eventually (Metric.ball_mem_nhds 0 hb)
    filter_upwards [hh] with D hD
    rw [dist_zero_right] at hD
    have h := (Complex.abs_re_le_norm _).trans_lt hD
    rw [Complex.sub_re] at h
    apply D.coeff_pos
    linarith only [(abs_lt.mp h).1,(D.h.real _ (ball_subset_closedBall D.inner)).2.2.1]
  obtain ⟨j₀,h⟩ := eventually_atTop.1 (eventually_comap.mp he)
  exact ⟨j₀,fun D hj => h _ hj D rfl⟩


theorem large_order (hb : 0 < b) (hr : 0 < r) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∃ j₀ : ℕ,
      ∀ {x P : ℝ} {p a : ℂ → ℂ}, Window b r M x p a → ∀ j ≥ j₀,
      K * j ≤ P → 0 < (coeff (kernel p a P) x j).re := by
  obtain ⟨j₀,h⟩ := large_positive hb r M
  have hL := mul_pos (limitRadius_pos hb hr hM) hb
  refine ⟨(limitRadius b r M*b)⁻¹,inv_pos.mpr hL,j₀+1,?_⟩
  intro x P p a hw j hj hP
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := (mul_pos (inv_pos.mpr hL) hj').trans_le hP
  have he : (j:ℝ) ≤ P * (limitRadius b r M * b) := by
    rwa [← div_le_iff₀ hL,div_eq_inv_mul]
  obtain ⟨ρ,hρ,hs⟩ := hw.exists_radius hj' hp he
  exact h ⟨x,p,a,hw,j,P,ρ,hj',hp,hρ.1,hρ.2,hs⟩ (Nat.le_of_succ_le hj)

end CLRT.Saddle

