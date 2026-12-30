module

public import CLRT.SectorRadialMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace CLRT.Sector

private def tail (s : ℝ) := s * Real.exp (-(s^2)/2)

private theorem tail_mass {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn tail (Ici x) ∧
    (∫ s in Ici x, tail s) = Real.exp (-(x^2)/2) := by
  let H (s : ℝ) := - Real.exp (-(s^2)/2)
  have h (s : ℝ) (_ : s ∈ Ici x) : HasDerivAt H (tail s) s := by
    have h' := ((((hasDerivAt_id' s).pow 2).neg.div_const 2).exp).neg
    convert h' using 1
    unfold tail
    simp only [Pi.neg_apply, Pi.pow_apply]
    ring
  have hn (s : ℝ) (hs : s ∈ Ioi x) : 0 ≤ tail s :=
    mul_nonneg (hx.trans (le_of_lt hs)) (Real.exp_pos _).le
  have ht : Tendsto H atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => -(s^2)/2) atTop atBot := by
      simp only [neg_div]
      exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop
        (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<2))
    simpa only [H, Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp h₁).neg
  rw [IntegrableOn,← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' h hn ht,
    (integral_Ioi_of_hasDerivAt_of_nonneg' h hn ht).trans (by simp [H])⟩


private def integrand (p : ℝ × ℝ) : ℝ :=
  (Ici (Real.sqrt p.1)).indicator (fun s => Real.exp (p.1/2) * tail s) p.2

private theorem integrand_nonneg (d s : ℝ) : 0 ≤ integrand (d,s) := by
  simp only [integrand, indicator, mem_Ici]
  split
  · next h => exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      ((Real.sqrt_nonneg d).trans h) (Real.exp_pos _).le)
  · exact le_rfl

private theorem integrand_integral {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun s => integrand (d,s)) ∧ (∫ s, integrand (d,s)) = 1 := by
  have h := tail_mass (Real.sqrt_nonneg d)
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mpr
    (h.1.const_mul (Real.exp (d/2))),?_⟩
  simp only [integrand]
  rw [integral_indicator measurableSet_Ici, integral_const_mul, h.2,
    Real.sq_sqrt hd, ← Real.exp_add]
  ring_nf
  simp

private theorem integrand_integrable (k : ℕ) :
    Integrable integrand ((chiSqLaw k).prod volume) := by
  have hm : Measurable integrand := by
    unfold integrand
    simp only [indicator, mem_Ici]
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (by unfold tail; fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨(chiSqLaw_nonneg _).mono (fun d hd => (integrand_integral hd).1),
    (integrable_const (1:ℝ)).congr ?_⟩
  filter_upwards [chiSqLaw_nonneg _] with d hd
  simp only [Real.norm_of_nonneg (integrand_nonneg d _)]
  exact (integrand_integral hd).2.symm


private def ballMass (k : ℕ) : ℝ := ∫ d in Icc (0:ℝ) 1, Real.exp (d/2) ∂chiSqLaw k

private theorem integrand_swapped (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ d, integrand (d,s) ∂chiSqLaw (n+1)) =
    ballMass (n+1) * (s^(n+2)*Real.exp (-(s^2)/2)) := by
  have h : (fun d => integrand (d,s)) =ᵐ[chiSqLaw (n+1)]
      (Icc 0 (s^2)).indicator (fun d => Real.exp (d/2)*tail s) := by
    filter_upwards [chiSqLaw_nonneg _] with d hd
    simp [integrand, indicator, Real.sqrt_le_iff, hs.le, hd]
  rw [integral_congr_ae h, integral_indicator measurableSet_Icc, integral_mul_const,
    scale_ball (n+1) hs (f := fun d => Real.exp (d/2)) (by fun_prop)]
  have he (x : ℝ) :
      (s^(n+1) * Real.exp ((1-s^2)*x/2)) * Real.exp ((s^2*x)/2) =
      s^(n+1)*Real.exp (x/2) := by
    rw [mul_assoc,← Real.exp_add]
    ring_nf
  simp only [he]
  rw [integral_const_mul, show n+2=n+1+1 from rfl, pow_succ _ (n+1)]
  unfold tail ballMass
  ring


private theorem mass_eq_one (n : ℕ) :
    ballMass (n+1) * (∫ s in Ioi (0:ℝ), s^(n+2) * Real.exp (-(s^2)/2)) = 1 := by
  have hi := integrand_integrable (n+1)
  have ha : (fun s => ∫ d, integrand (d,s) ∂chiSqLaw (n+1)) =ᵐ[volume]
      (Ioi (0:ℝ)).indicator (fun s => ballMass (n+1) * (s^(n+2)*Real.exp (-(s^2)/2))) := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 from by rw [ae_iff]; simp] with s hs
    rcases lt_or_gt_of_ne hs with h | h
    · have h' (d : ℝ) : ¬ Real.sqrt d ≤ s := not_le.mpr (h.trans_le (Real.sqrt_nonneg _))
      simp [integrand,indicator,h',h.not_gt]
    · rw [indicator_of_mem (mem_Ioi.mpr h), integrand_swapped n h]
  have hb : (fun d => ∫ s, integrand (d,s)) =ᵐ[chiSqLaw (n+1)] fun _ => (1:ℝ) :=
    (chiSqLaw_nonneg _).mono fun _ hd => (integrand_integral hd).2
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi, ← integral_congr_ae ha,
    ← integral_prod_symm _ hi, integral_prod _ hi, integral_congr_ae hb]
  simp

/-- The endpoint normalization of the radial factor in the sector estimate.
Integrate the Gaussian tail first, then exchange the radius and chi-square integrals. -/
theorem g_zero (n : ℕ) : g n 0 *
    ↑(∫ s in Ioi (0:ℝ), s^(n+2) * Real.exp (-(s^2)/2)) = 1 := by
  have hreal : g n 0 = (↑(ballMass (n+1)) : ℂ) := by
    rw [g,ballMass,← integral_complex_ofReal]
    simp
  rw [hreal,← Complex.ofReal_mul,mass_eq_one,Complex.ofReal_one]

end CLRT.Sector

