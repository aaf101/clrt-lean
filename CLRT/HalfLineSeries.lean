module
public import CLRT.HalfLinePowers
import all CLRT.LaplaceComposeSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Termwise integration of the zero-extended convolution series (`lem:flat`). -/
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology
namespace CLRT.Laplace.HalfLine
open Volterra Singularity Kummer
variable {d t K N ρ : ℝ} {c : ℂ} {f g : ℂ → ℂ}

private theorem integrate_series {F : ℕ → ℝ → ℂ} (hi : ∀ j, Integrable (F j))
    (hu : Summable (fun j => ∫ x, ‖F j x‖)) :
    Integrable (fun x => ∑' j, F j x) ∧
    (∫ x, ‖∑' j, F j x‖) ≤ ∑' j, ∫ x, ‖F j x‖ := by
  have hn (j : ℕ) : 0 ≤ ∫ x, ‖F j x‖ := integral_nonneg fun _ => norm_nonneg _
  have he : (∫⁻ x, ‖∑' j, F j x‖ₑ) ≤ ENNReal.ofReal (∑' j, ∫ x, ‖F j x‖) := by
    apply (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm (f:=fun i => F i x)).trans
    rw [lintegral_tsum (fun j => (hi j).aestronglyMeasurable.eNorm),
      ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact le_of_eq (tsum_congr fun j => (ofReal_integral_norm_eq_lintegral_eNorm (hi j)).symm)
  have hs : Integrable (fun x => ∑' j, F j x) :=
    ⟨AEStronglyMeasurable.tsum fun j => (hi j).1,hasFiniteIntegral_iff_eNorm.mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hs] at he
  exact ⟨hs,(ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn)).mp he⟩

private def summand (t d : ℝ) (f g : ℂ → ℂ) (c : ℂ) (j : ℕ) (x : ℝ) :=
  Singularity.coeff g c (j+1) * damp t (conv (zeroExtend d f) (j+1)) x

private theorem single (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hρ : 0 < ρ) (hN : 0 ≤ N) (ha : AnalyticOnNhd ℂ g (closedBall c ρ))
    (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N) (hs : K/t ≤ ρ/4) (j : ℕ) :
    Integrable (summand t d f g c j) ∧
    (∫ x, summand t d f g c j x) = Singularity.coeff g c (j+1) * (LT t d f)^(j+1) ∧
    (∫ x, ‖summand t d f g c j x‖) ≤ (N/2) * (1/2)^j := by
  obtain ⟨hi,he,hu⟩ := powers hd ht hK hc hf j
  refine ⟨hi.const_mul _,?_,?_⟩
  · simp only [summand,integral_const_mul,he]
  simp only [summand,norm_mul,integral_const_mul]
  apply (mul_le_mul (Singularity.coeff_bound hρ ha hb (j+1)) hu
    (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans
  rw [div_mul_eq_mul_div,mul_div_assoc,← div_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show K/t/ρ ≤ 1/2 by rw [div_le_iff₀ hρ]; linarith) (j+1)) hN).trans_eq
  rw [pow_succ]; ring

/-- `lem:flat`. The series of absolute integrals is bounded by a geometric
sum. In the half-line transform there is no discarded triangle. -/
theorem full_series (hd : 0 ≤ d) (ht : 0 < t) (hK : 0 ≤ K)
    (hc : ContinuousOn (fun x : ℝ => f x) (Icc 0 d))
    (hf : ∀ x ∈ Icc (0:ℝ) d, ‖f x‖ ≤ K)
    (hρ : 0 < ρ) (hN : 0 ≤ N) (ha : AnalyticOnNhd ℂ g (closedBall c ρ))
    (hb : ∀ z ∈ closedBall c ρ, ‖g z‖ ≤ N) (hs : K/t ≤ ρ/4) :
    let H := damp t (Volterra.kernel (zeroExtend d f) (Singularity.coeff g c))
    Integrable H ∧ (∫ x, ‖H x‖) ≤ N ∧ (∫ x, H x) = g (c + LT t d f) - g c := by
  let F := summand t d f g c
  have hi (j : ℕ) : Integrable (F j) := (single hd ht hK hc hf hρ hN ha hb hs j).1
  have hle (j : ℕ) : (∫ x, ‖F j x‖) ≤ (N/2)*(1/2)^j :=
    (single hd ht hK hc hf hρ hN ha hb hs j).2.2
  have hn (j : ℕ) : 0 ≤ ∫ x, ‖F j x‖ := integral_nonneg fun _ => norm_nonneg _
  have hu := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (N/2)
  have hm := Summable.of_nonneg_of_le hn hle hu.summable
  have he : damp t (Volterra.kernel (zeroExtend d f) (Singularity.coeff g c)) =
      fun x => ∑' j, F j x := by
    ext x
    simp only [damp,Volterra.kernel,← tsum_mul_left,F,summand]
    exact tsum_congr fun j => mul_left_comm _ _ _
  dsimp only
  rw [he]
  obtain ⟨hi',hl⟩ := integrate_series hi hm
  refine ⟨hi',hl.trans ((hm.tsum_le_tsum hle hu.summable).trans_eq
    (hu.tsum_eq.trans (by ring))),?_⟩
  have hh := hasSum_integral_of_summable_integral_norm hi hm
  have htay := taylor_shift hρ ((LT_bound hd ht hK hf).trans hs) ha
  refine (hh.congr_fun ?_).unique htay
  intro j
  exact (single hd ht hK hc hf hρ hN ha hb hs j).2.1.symm

end CLRT.Laplace.HalfLine
