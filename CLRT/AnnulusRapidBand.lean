module
public import CLRT.AnnulusCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Integration over the smaller annulus of Appendix F.4 (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

open Metric

private def outer (k : ℕ) (B : ℝ) :=
  {S : Fin k → ℝ | (log B)^2 ≤ colSq S} ×ˢ closedBall (0 : Fin k → ℝ) (2*B)

private theorem outer_subset (k : ℕ) (B : ℝ) : outer k B ⊆ disc k (2*B) :=
  prod_mono (subset_univ _) (Subset.refl _)

private theorem outer_decay (k N : ℕ) :
    ∀ᶠ B : ℝ in atTop, (reference k).real (outer k B) ≤ 1/B^N := by
  let M := ∫ S : Fin k → ℝ, exp (colSq S/8) ∂gaussian 0
  have hM : 0 ≤ M := integral_nonneg fun _ => (exp_pos _).le
  have hv : 0 ≤ unitVol k := ENNReal.toReal_nonneg
  filter_upwards [Tail.log_absorb k N
    (show 0 < M * 2^k * unitVol k + 1 by positivity),eventually_gt_atTop (0:ℝ)] with B he hB
  let μ := gaussian (0:Fin k → ℝ)
  let E := {S : Fin k → ℝ | (log B)^2 ≤ colSq S}
  have ht : μ.real E ≤ M*exp (-((log B)^2/4)/8) := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => (exp_pos _).le) (Tail.noise_weight k) (exp ((log B)^2/4/8))
    rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hs =>
      exp_le_exp.mpr (by linarith [show (log B)^2 ≤ _ from hs,sq_nonneg (log B)])))
      (exp_pos _).le).trans h
  have hvol := disc_size k (show 0 ≤ 2*B by positivity)
  rw [disc,reference,measureReal_prod_prod,probReal_univ,one_mul] at hvol
  rw [outer,reference,measureReal_prod_prod,hvol]
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  apply le_trans _ he
  rw [mul_pow]
  nlinarith only [show 0 ≤ B^k * exp (-((log B)^2/4)/8) by positivity]

private theorem thin_decay (n N : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ B : ℝ in atTop,
      (reference (n+2)).real (thin n α B (1/B^(n+2+N+1))) ≤ 1/B^N := by
  let k := n+2
  let C := (k:ℝ)*(2/(zStar hα)^2) * (2^k*unitVol k)
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (0:ℝ)] with B hc hB
  refine (thin_size n hα hB.le (show 0 < 1/B^(n+2+N+1) by positivity)).trans ?_
  change (k:ℝ) * (2*(1/B^(k+N+1))/(zStar hα)^2) * ((2*B)^k*unitVol k) ≤ _
  rw [pow_succ,pow_add,mul_pow]
  have hz := (zStar_spec hα).1
  unfold C at hc
  field_simp at hc ⊢
  linarith only [hc]

theorem rapid_band_of_covered (ht : α ≤ alphaZero) (hq : Covered C n hα) (N : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
      (∫ p in band (n+2) B, |delta ψ (clrtLevel n hα).1 p| ∂reference (n+2)) ≤ 1/B^N := by
  let P := n+2+(N+1)+1
  filter_upwards [far_bound ht hq (N+1) P,thin_decay n (N+1) hα,outer_decay (n+2) (N+1),
    eventually_ge_atTop (3:ℝ)] with B hf hs ho hB ψ hψ
  let w := 1/B^P
  let D := band (n+2) B \ far n α B w
  let φ := (clrtLevel n hα).1
  have hd : D ⊆ thin n α B w ∪ outer (n+2) B := by
    intro p hp
    by_cases hx : (log B)^2 ≤ colSq p.1
    · exact Or.inr ⟨hx,(band_subset _ _ hp.1).2⟩
    exact Or.inl (by_contra fun hn => hp.2 ⟨⟨hp.1,(not_le.mp hx).le⟩,hn⟩)
  have hu := measure_union_ne_top (thin_finite n α B w)
    ((measure_mono (outer_subset _ B)).trans_lt (disc_finite _ _).lt_top).ne
  have hi : (∫ p in D, |delta ψ φ p| ∂reference (n+2)) ≤ 1/B^(N+1) + 1/B^(N+1) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono hd).trans_lt hu.lt_top)
      (C:=1) (fun p _ => by rw [Real.norm_eq_abs,abs_abs]; exact delta_le _ _ _)).trans ?_
    rw [one_mul]
    exact (measureReal_mono hd hu).trans ((measureReal_union_le _ _).trans (add_le_add hs ho))
  unfold D at hi
  rw [setIntegral_sdiff (far_measurable n hα B w) (delta_int ψ φ (band_finite _ B))
    (fun _ hp => hp.1.1)] at hi
  have hv : 3*(1/B^(N+1)) ≤ 1/B^N := by
    have hb : 0 < B := by linarith
    rw [pow_succ]; field_simp; exact hB
  have hfar := hf ψ hψ
  unfold φ w at hi
  linarith only [hi,hv,hfar]

end CLRT.Annulus
