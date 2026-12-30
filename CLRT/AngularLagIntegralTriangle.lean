module

public import CLRT.AngularLagIntegralOuter
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact triangular cancellation identity for `lem:flat`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Volterra

variable {ω : ℂ} {q d : ℝ} {g b m : ℝ → ℂ} {L : ℝ → ℝ → ℂ}

private theorem triangle_weight_integrable {F : ℝ → ℝ → ℂ} (hd : 0 ≤ d)
    (hi : IntegrableOn (Function.uncurry (weightedLag ω q F)) (lagTriangle d)) :
    IntervalIntegrable (fun ξ : ℝ => (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1) *
      ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * F ξ r) volume 0 d := by
  let H := (lagTriangle d).indicator (Function.uncurry (weightedLag ω q F))
  have hH : Integrable H ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff (measurable_lagTriangle _)).mpr hi
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hd]
  refine hH.integral_prod_left.integrableOn.congr_fun ?_ measurableSet_Icc
  intro ξ hξ
  dsimp only
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (sub_nonneg.mpr hξ.2),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  have he : (ξ,r) ∈ lagTriangle d ↔ r ∈ Icc 0 (d-ξ) := by
    simp only [lagTriangle, mem_ofPred_eq, mem_Icc, hξ.1, true_and, le_sub_iff_add_le',add_comm ξ r]
  by_cases hr : r ∈ Icc 0 (d-ξ)
  · rw [indicator_of_mem hr]
    exact indicator_of_mem (he.mpr hr) _
  · rw [indicator_of_notMem hr]
    exact indicator_of_notMem (fun ht => hr (he.mp ht)) _

private theorem triangle_eval (hd : 0 ≤ d)
    (hi : IntegrableOn (Function.uncurry
      (weightedLag ω q (fun ξ r => L ξ r * m (ξ+r)))) (lagTriangle d))
    (he : ∀ x ∈ Icc (0:ℝ) d, b x + (x:ℂ) *
      (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * L (t*x) ((1-t)*x)) = 0) :
    outer ω q d (fun ξ => ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * (L ξ r * m (ξ+r))) =
      -outer ω q d (fun ξ => b ξ * m ξ) := by
  unfold outer
  rw [triangle_weighted hd hi, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hd]
  intro ξ hξ
  have hx : (ξ:ℂ) * (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * L (t*ξ) ((1-t)*ξ)) =
      -b ξ := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (he ξ hξ))
  dsimp only
  have ha (t : ℝ) : t*ξ + (1-t)*ξ = ξ := by ring
  simp_rw [ha, ← mul_assoc, intervalIntegral.integral_mul_const]
  rw [← mul_assoc, mul_assoc _ (ξ:ℂ), hx]
  ring

/-- `lem:flat`. Exactly cancel the part of the kernel whose total
lag stays at most d, evaluating the multiplier at the common lag. -/
theorem outer_cancel_exact (q : ℝ) (hd : 0 ≤ d) (hω : 0 < ω.re)
    (hg : ContinuousOn g (Icc 0 d)) (hb : ContinuousOn b (Icc 0 d))
    (hm : ContinuousOn m (Icc 0 d))
    (hL : ContinuousOn (Function.uncurry L) (Icc 0 d ×ˢ Icc 0 d))
    (he : ∀ x ∈ Icc (0:ℝ) d, b x + (x:ℂ) *
      (∫ t in (0:ℝ)..1, (t:ℂ)^(ω-1) * L (t*x) ((1-t)*x)) = 0) :
    outer ω q d (fun ξ => g ξ * m ξ) =
      outer ω q d (fun ξ => (g ξ - b ξ) * m ξ -
        ∫ r in (0:ℝ)..d-ξ, (Real.exp (-q*r/2):ℂ) * (L ξ r * m (ξ+r))) := by
  have hf : ContinuousOn (Function.uncurry (fun ξ r => L ξ r * m (ξ+r))) (lagTriangle d) :=
    (hL.mono (lagTriangle_subset d)).mul (hm.comp (continuous_fst.add continuous_snd).continuousOn
      (fun _ hp => ⟨add_nonneg hp.1 hp.2.1,hp.2.2⟩))
  have hi := weightedLag_integrable q hd hω hf
  have h := triangle_eval hd hi he
  unfold outer at h ⊢
  simp_rw [sub_mul,mul_sub]
  have h₁ := outer_integrable q hd hω (hg.mul hm)
  have h₂ := outer_integrable q hd hω (hb.mul hm)
  simp only [Pi.mul_apply] at h₁ h₂
  dsimp only at h
  rw [intervalIntegral.integral_sub (h₁.sub h₂) (triangle_weight_integrable hd hi),
    intervalIntegral.integral_sub h₁ h₂, h]
  ring

end CLRT.Volterra
