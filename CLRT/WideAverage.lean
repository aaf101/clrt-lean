module
public import CLRT.WideSector
public import CLRT.SectorChiMoments
public import CLRT.SectorContourDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Uniform complex chi-square integral expansion (`eq:calibration-large`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Wide
open Scale
variable {x r K A d t : ℝ} {w z : ℂ}

local notation "F" => radialCDF 0

private def E (w : ℂ) (d : ℝ) := Complex.exp (w*((d:ℂ)/2))

private theorem E_bound (hw : ‖w‖ < 31/32) (hd : 0 ≤ d) :
    ‖E w d‖ ≤ Real.exp ((31/32)*(d/2)) := by
  rw [E,Complex.norm_exp,Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hd,Complex.norm_ofNat]
  gcongr

private theorem E_int (hw : ‖w‖ < 31/32) (k m : ℕ) :
    Integrable (fun d : ℝ => E w d * (d:ℂ)^m) (chiSqLaw k) := by
  refine (envelope k m).mono' (by unfold E; fun_prop) ?_
  filter_upwards [chiSqLaw_nonneg k] with d hd
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right (E_bound hw hd) (by positivity)

private def R (w z : ℂ) (A d : ℝ) :=
  E w d * (F (z * (Real.sqrt (1-d/A^2):ℂ)) - F z + linear z * (↑(d/A^2):ℂ))

private def P (w z : ℂ) (A d : ℝ) :=
  E w d * F z - E w d * (d:ℂ) * (linear z / (A:ℂ)^2)

private theorem P_integral (n : ℕ) (hw : ‖w‖ < 31/32) (hA : 0 < A) (z : ℂ) :
    Integrable (P w z A) (chiSqLaw (n+1)) ∧
    Complex.sqrt (1-w)^(n+1) * (∫ d, P w z A d ∂chiSqLaw (n+1)) =
      F z - ((n:ℂ)+1)*linear z / ((A:ℂ)^2*(1-w)) := by
  have h0 : Integrable (E w) (chiSqLaw (n+1)) := by simpa using E_int hw (n+1) 0
  have h1 : Integrable (fun d : ℝ => E w d * (d:ℂ)) (chiSqLaw (n+1)) := by
    simpa using E_int hw (n+1) 1
  have hw' : ‖w‖ < 1 := by linarith
  have hA' : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hn : 1-w ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at hw'; exact lt_irrefl _ hw')
  refine ⟨(h0.mul_const _).sub (h1.mul_const _),?_⟩
  unfold P
  rw [integral_sub (h0.mul_const _) (h1.mul_const _),integral_mul_const,integral_mul_const,
    mul_sub,← mul_assoc,← mul_assoc]
  unfold E
  rw [moment_zero n hw',moment_one n hw']
  field_simp

private def D (n : ℕ) :=
  ∫ d, Real.exp ((31/32)*(d/2))*d^2 ∂chiSqLaw (n+1)

private theorem remainder (n : ℕ) (hw : ‖w‖ < 31/32) (hA : 0 < A) (hK : 0 < K)
    (he : ∀ t : ℝ, 0 ≤ t →
      ‖F (z * (Real.sqrt (1-t) : ℂ)) - F z + linear z * t‖ ≤ K * t^2) :
    Integrable (R w z A) (chiSqLaw (n+1)) ∧
    ‖∫ d, R w z A d ∂chiSqLaw (n+1)‖ ≤ D n * (K / A^4) := by
  have ht := (envelope (n+1) 2).mul_const (K / A^4)
  have hb : ∀ᵐ d ∂chiSqLaw (n+1), ‖R w z A d‖ ≤
      Real.exp ((31/32)*(d/2))*d^2*(K / A^4) := by
    filter_upwards [chiSqLaw_nonneg _] with d hd
    rw [R,norm_mul]
    refine (mul_le_mul (E_bound hw hd) (he _ (by positivity)) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    field_simp
  have hf : Measurable F := (continuous_iff_continuousAt.mpr
    (fun z => (radialCDF_analytic 0 z).continuousAt)).measurable
  refine ⟨ht.mono' (by unfold R E; fun_prop) hb,?_⟩
  rw [D,← integral_mul_const]
  exact norm_integral_le_of_norm_le ht hb

/-- Appendix C.2. The expansion of M is uniform in the first semiaxis z
on each bounded disk. Here G₁(c) = F(z) with c = z² and cG₁'(c) = linear z. -/
theorem expansion (n : ℕ) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℂ, 0 < ‖X‖ → ‖X‖/3 < X.re → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖M n X z - (F z - ((n:ℂ)+1)*linear z/X)‖ ≤ K/‖X‖^2 := by
  obtain ⟨C,hC,h⟩ := radial_error hr
  have hn : 0 ≤ D n := integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine ⟨2^(n+1)*(D n+1)*C/9,by positivity,?_⟩
  intro X hx hrx z hz
  obtain ⟨A,w,hA,ha,hw,hx',hs⟩ := normalize hx hrx
  obtain ⟨hi,hb⟩ := remainder n hw hA hC (h z hz)
  obtain ⟨hj,hj'⟩ := P_integral n hw hA z
  have hid (d : ℝ) : R w z A d + P w z A d =
      Complex.exp (w*((d:ℂ)/2)) * F (z * (Real.sqrt (1-d/A^2):ℂ)) := by
    simp only [P,R,E,Complex.ofReal_div,Complex.ofReal_pow]
    ring
  rw [← hx'] at hj'
  rw [M,hs,← windowIntegral_eq_unit n hA (by linarith : ‖w‖ < 1),windowIntegral,
    ← hj',← mul_sub]
  simp_rw [← hid]
  rw [integral_add hi hj,add_sub_cancel_right,norm_mul,norm_pow]
  have ht : ‖Complex.sqrt (1-w)‖ ≤ 2 := by
    have ht' := norm_sub_le (1:ℂ) w
    rw [norm_one] at ht'
    have he : ‖Complex.sqrt (1-w)‖^2 = ‖1-w‖ := by rw [← norm_pow,Sector.sqrt_sq]
    nlinarith
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _) hb (norm_nonneg _)
    (by positivity)).trans ?_
  rw [show A^4 = (3*‖X‖)^2 by rw [← ha]; ring]
  field_simp
  linarith
end CLRT.Wide
