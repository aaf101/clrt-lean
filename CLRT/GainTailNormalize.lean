module

public import CLRT.GainTailWeight

/-! A normalized integrable majorant on exponentially shrinking angle intervals. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology CLRT.AngularMixture
namespace CLRT.ABC
variable {k n : ℕ} {C : Coordinates} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {V : Set ℂ} {s f : ℂ → ℂ} {ν v b M N : ℝ}
  {K : ℂ → ℝ → ℝ → ℂ} {t ρ : ℝ}

/-- The angular weight is normalized so that its mass on its support is 1/(σ+1). -/
def tailWeight (δ σ : ℝ) (p : (Fin k → ℝ) × ℝ) :=
  if p.2 ≤ Real.exp (-δ*Q p.1) then p.2^σ * Real.exp (δ*(1+σ)*Q p.1) else 0

private theorem weight_slice {σ : ℝ} (hs : -1 < σ) (δ : ℝ) (W : Fin k → ℝ) :
    IntegrableOn (fun x => tailWeight δ σ (W,x)) (Ioc (0:ℝ) v) ∧
    (∫ x in Ioc (0:ℝ) v, ‖tailWeight δ σ (W,x)‖) ≤ 1/(σ+1) := by
  let D := Real.exp (-δ*Q W)
  let A := Real.exp (δ*(1+σ)*Q W)
  let g := fun x : ℝ => x^σ * A
  let F := (Ioc 0 D).indicator g
  have hD : 0 < D := Real.exp_pos _
  have hA : 0 < A := Real.exp_pos _
  have hg : IntegrableOn g (Ioc 0 D) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D) hs).1.mul_const A
  have hi : Integrable F := hg.integrable_indicator measurableSet_Ioc
  have he : ∀ x ∈ Ioc (0:ℝ) v, tailWeight δ σ (W,x) = F x := by
    intro x hx
    simp only [tailWeight,F,g,Set.indicator,mem_Ioc,hx.1,true_and,D,A]
  have hn (x : ℝ) : 0 ≤ F x := by
    by_cases h : x ∈ Ioc 0 D
    · rw [show F x = g x from indicator_of_mem h _]
      exact mul_nonneg (Real.rpow_nonneg h.1.le _) hA.le
    · rw [show F x = 0 from indicator_of_notMem h _]
  refine ⟨hi.integrableOn.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioc,?_⟩
  have hnorm : ∀ x ∈ Ioc (0:ℝ) v, ‖tailWeight δ σ (W,x)‖ = F x := by
    intro x hx
    rw [he x hx,Real.norm_of_nonneg (hn x)]
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm]
  refine (setIntegral_le_integral hi (ae_of_all _ hn)).trans_eq ?_
  unfold F
  rw [integral_indicator measurableSet_Ioc]
  unfold g
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hD.le,
    integral_rpow (.inl hs),Real.zero_rpow (by linarith : σ+1 ≠ 0),sub_zero]
  unfold D A
  rw [← Real.exp_mul, div_mul_eq_mul_div, ← Real.exp_add]
  ring_nf
  simp

theorem tailWeight_integrable {σ : ℝ} (hs : -1 < σ) (δ : ℝ) (v : ℝ)
    {I : (Fin k → ℝ) → ℝ} (hm : Measurable I) (hi : Integrable I) :
    Integrable (fun p => tailWeight δ σ p * I p.1) (gainLaw k v) := by
  have ht : Measurable (tailWeight (k := k) δ σ) := by
    unfold tailWeight
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_snd (by unfold Q colSq; fun_prop)
    · unfold Q colSq
      fun_prop
  have h : Measurable (fun p : (Fin k → ℝ) × ℝ => tailWeight δ σ p * I p.1) :=
    ht.mul (hm.comp measurable_fst)
  refine (integrable_prod_iff h.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun W => (weight_slice (v := v) hs δ W).1.mul_const (I W)
  · refine (hi.norm.const_mul (1/(σ+1))).mono'
      h.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    refine ae_of_all _ fun W => ?_
    simp only [norm_mul]
    rw [Real.norm_of_nonneg (integral_nonneg (fun x =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _))),integral_mul_const]
    exact mul_le_mul_of_nonneg_right (weight_slice hs δ W).2 (norm_nonneg _)

end CLRT.ABC
