module

public import CLRT.SectorRadial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric
namespace CLRT.Sector

/-- Scaling on a bounded ball, for the endpoint normalization in `lem:exact`. -/
theorem scale_ball (k : ℕ) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y in Icc 0 (a^2), f y ∂chiSqLaw k) =
    ∫ x in Icc (0:ℝ) 1, (a^k * Real.exp ((1-a^2)*x/2)) * f (a^2*x) ∂chiSqLaw k := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    chi_scale k ha (hf.indicator measurableSet_Icc)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have h : a^2*x ∈ Icc (0:ℝ) (a^2) ↔ x ∈ Icc (0:ℝ) 1 := by
    simp only [mem_Icc,mul_le_iff_le_one_right (sq_pos_of_pos ha),
      mul_nonneg_iff_of_pos_left (sq_pos_of_pos ha)]
  simp only [indicator,h]
  split <;> simp


theorem scale_ball_complex (k : ℕ) {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ y in Icc 0 (a^2), f y ∂chiSqLaw k) =
    ∫ x in Icc (0:ℝ) 1, ((↑(a^k * Real.exp ((1-a^2)*x/2)) : ℂ) * f (a^2*x))
      ∂chiSqLaw k := by
  have hi : IntegrableOn f (Icc 0 (a^2)) (chiSqLaw k) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun x => (↑(a^k * Real.exp ((1-a^2)*x/2)) : ℂ) * f (a^2*x))
      (Icc (0:ℝ) 1) (chiSqLaw k) :=
    (show Continuous (fun x => (↑(a^k * Real.exp ((1-a^2)*x/2)) : ℂ) * f (a^2*x))
      by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integral_re_add_im hi, ← integral_re_add_im hj,
    scale_ball k ha (show Measurable (fun x => RCLike.re (f x)) by fun_prop),
    scale_ball k ha (show Measurable (fun x => RCLike.im (f x)) by fun_prop)]
  have hr (c : ℝ) (z : ℂ) : RCLike.re ((c:ℂ)*z) = c * RCLike.re z := Complex.re_ofReal_mul _ _
  have him (c : ℝ) (z : ℂ) : RCLike.im ((c:ℂ)*z) = c * RCLike.im z := Complex.im_ofReal_mul _ _
  simp only [hr,him]

theorem residual_scale (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    (∫ d in Icc (0:ℝ) t, Complex.exp ((1-w^2)*((d:ℂ)/2)) ∂chiSqLaw (n+1)) =
    ((Real.sqrt t:ℂ)^(n+1) * g n (w^2*t)) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  let a := Real.sqrt t
  have ha := Real.sqrt_pos.mpr h
  have he : a^2 = t := Real.sq_sqrt ht
  let f : ℝ → ℂ := fun d => Complex.exp ((1-w^2)*((d:ℂ)/2))
  have hs := scale_ball_complex (n+1) ha (f := f) (by unfold f; fun_prop)
  rw [show Real.sqrt t = a from rfl] at hs
  rw [he] at hs
  rw [hs,g,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro d
  dsimp only [f,a]
  push_cast
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  ring

end CLRT.Sector
