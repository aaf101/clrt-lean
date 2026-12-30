module

public import CLRT.PlugScatterChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independence of the projected Gram and total scatter in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle

variable {n k m : ℕ} {S A B K : Mat}

private theorem det_identity (k m : ℕ) (hS : S ∈ pd) :
    det S * √(det S) * det S ^ (((k:ℝ)-3)/2) * det S ^ (((m:ℝ)-3)/2) =
      det S ^ ((((k+m:ℕ):ℝ)-3)/2) := by
  have hs : 0 < det S := hS.2
  rw [Real.sqrt_eq_rpow]
  have he : det S * det S^(1/2:ℝ) = det S^(1+(1/2:ℝ)) := by
    rw [Real.rpow_add hs,Real.rpow_one]
  rw [he,← Real.rpow_add hs,← Real.rpow_add hs]
  congr 1
  push_cast
  ring


private theorem trace_identity (S A : Mat) :
    exp (-(S.1+S.2.2)/2) = exp (-(A.1+A.2.2)/2) *
      exp (-((S-A).1+(S-A).2.2)/2) := by
  rw [← Real.exp_add]
  congr 1
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

/-- `sec:pluglik`. After the Jacobian, the two Wishart densities
factor exactly into a projected Gram density and a total-scatter density. -/
theorem density_factor (hk : 2 ≤ k) (hm : 2 ≤ m) (hS : S ∈ pd) (hK : K ∈ domain) :
    det S * √(det S) * (wishart k (expand S K) * wishart m (S-expand S K)) =
      betaWeight k m K * wishart (k+m) S := by
  have hs : 0 < det S := hS.2
  have h₁ : 0 < det K := hK.1.2
  have h₂ : 0 < det (Id2-K) := hK.2.2
  have hc := constant_pos (show 2 ≤ k+m by omega)
  unfold wishart betaWeight
  rw [det_expand hS,det_sub_expand hS,Real.mul_rpow hs.le h₁.le,
    Real.mul_rpow hs.le h₂.le,← det_identity k m hS,trace_identity S (expand S K)]
  field_simp


private theorem density_factor_ennreal (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hS : S ∈ pd) (hK : K ∈ domain) :
    ENNReal.ofReal (det S * √(det S)) * (ENNReal.ofReal (wishart k (expand S K)) *
      ENNReal.ofReal (wishart m (S-expand S K))) =
      ENNReal.ofReal (betaWeight k m K) * ENNReal.ofReal (wishart (k+m) S) := by
  have hs : 0 < det S := hS.2
  have h₁ := wishart_pos hk ((expand_mem hS K).mpr hK).1
  rw [← ENNReal.ofReal_mul h₁.le,← ENNReal.ofReal_mul (by positivity),
    density_factor hk hm hS hK, ENNReal.ofReal_mul (betaWeight_pos hk hm hK).le]


private theorem product_density {s t : Set Mat} {f g : Mat → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    {h : Mat × Mat → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ p, h p ∂((volume.restrict s).withDensity (fun A => ENNReal.ofReal (f A))).prod
        ((volume.restrict t).withDensity (fun B => ENNReal.ofReal (g B)))) =
      ∫⁻ A in s, ∫⁻ B in t, (ENNReal.ofReal (f A) * ENNReal.ofReal (g B)) * h (A,B) := by
  have hm : Measurable (fun p : Mat × Mat => ENNReal.ofReal (f p.1) *
      ENNReal.ofReal (g p.2)) := (hf.ennreal_ofReal.comp measurable_fst).mul
    (hg.ennreal_ofReal.comp measurable_snd)
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hm hh, lintegral_prod _ (hm.mul hh).aemeasurable]
  rfl


def projectTotal (p : Mat × Mat) := (project p.1 (p.1+p.2),p.1+p.2)

theorem projectTotal_measurable : Measurable projectTotal :=
  (project_measurable.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).prodMk
    (measurable_fst.add measurable_snd)

/-- `sec:pluglik`. Applying the QR reduction to the pair of independent
central scatters gives the exact product law of K and S. -/
theorem scatter_factor (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ((wishartLaw k).prod (wishartLaw m)).map projectTotal =
      (betaLaw k m).prod (wishartLaw (k+m)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have he : Measurable (fun p => f (projectTotal p)) := hf.comp projectTotal_measurable
  let g := fun A B : Mat =>
    (ENNReal.ofReal (wishart k A) * ENNReal.ofReal (wishart m B)) * f (projectTotal (A,B))
  have hg : Measurable (Function.uncurry g) :=
    (((wishart_measurable k).ennreal_ofReal.comp measurable_fst).mul
      ((wishart_measurable m).ennreal_ofReal.comp measurable_snd)).mul he
  let h := fun K S : Mat =>
    (ENNReal.ofReal (betaWeight k m K) * ENNReal.ofReal (wishart (k+m) S)) * f (K,S)
  have hh : Measurable (Function.uncurry h) :=
    (((betaWeight_measurable k m).ennreal_ofReal.comp measurable_fst).mul
      ((wishart_measurable (k+m)).ennreal_ofReal.comp measurable_snd)).mul hf
  rw [lintegral_map hf projectTotal_measurable,wishartLaw,wishartLaw,betaLaw,wishartLaw,
    product_density (wishart_measurable k) (wishart_measurable m) he,
    product_density (betaWeight_measurable k m) (wishart_measurable (k+m)) hf]
  change (∫⁻ A in pd, ∫⁻ B in pd, g A B) = ∫⁻ K in domain, ∫⁻ S in pd, h K S
  rw [gram_change hg,lintegral_lintegral_swap hh.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem pd_measurable] with S hS
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem domain_measurable] with K hK
  simp only [g,h,projectTotal,add_sub_cancel,project_expand hS K,
    ← mul_assoc,← density_factor_ennreal hk hm hS hK]

end CLRT.Plug
