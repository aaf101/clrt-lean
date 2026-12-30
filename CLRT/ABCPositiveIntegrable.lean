module

public import CLRT.ABCPositiveBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint integrability in the conditional loss representation in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory CLRT.Volterra CLRT.FirstOrder
namespace CLRT.ABC

variable {n : ℕ} {α L D ν v σ : ℝ} {s : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}

private theorem atom_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hd : 0 ≤ D) (hv : 0 ≤ v) (hc : ContinuousOn (fun p : ℝ × ℝ => A s w L p.1 p.2)
      (Icc 0 D ×ˢ Icc 0 v)) (ν : ℝ) (i : ℕ) (σ : ℝ) :
    AEStronglyMeasurable (fun p => lossAtom n hα ψ s w ν L i σ p)
      ((lossLaw (n+2) v).prod (volume.restrict (Ioc (0:ℝ) D))) := by
  let clip (p : (Columns (n+2) × ℝ × ℝ × ℝ) × ℝ) :=
    (max 0 (min D p.2), max 0 (min v p.1.2.1))
  have ha := (hc.comp_continuous (f := clip) (by unfold clip; fun_prop)
    (fun _ => ⟨⟨le_max_left _ _,max_le hd (min_le_left _ _)⟩,
      ⟨le_max_left _ _,max_le hv (min_le_left _ _)⟩⟩)).measurable
  have ham : AEMeasurable (fun p : (Columns (n+2) × ℝ × ℝ × ℝ) × ℝ =>
      A s w L p.2 p.1.2.1) ((lossLaw (n+2) v).prod (volume.restrict (Ioc (0:ℝ) D))) := by
    refine ha.aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lossLaw_mem (n+2) v),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hξ
    simp only [Function.comp_apply,clip,min_eq_right hξ.2,max_eq_right hξ.1.le,
      min_eq_right hp.1.2,max_eq_right hp.1.1.le]
  have hm := lossFactor_measurable n hα ψ i
  have hP := lossPhase_measurable n hα i σ
  unfold lossAtom
  apply AEMeasurable.aestronglyMeasurable
  exact (Measurable.aemeasurable (by fun_prop)).mul
    ((((Measurable.aemeasurable (by fun_prop)).mul ham).mul
      (Measurable.aemeasurable (by fun_prop))).mul (Measurable.aemeasurable (by fun_prop)))

private theorem atom_norm (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hL : L < 1) (ν : ℝ) (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1)
    (p : Columns (n+2) × ℝ × ℝ × ℝ)
    (hx : p.2.1 ∈ Ioc (0:ℝ) 1) (ht : p.2.2.1 ∈ Icc (0:ℝ) 1)
    (hr : p.2.2.2 ∈ Icc (0:ℝ) 1) {ξ B : ℝ} (hξ : ξ ∈ Ioc (0:ℝ) L)
    (hb : ‖A s w L ξ p.2.1‖ ≤ B) :
    ‖lossAtom n hα ψ s w ν L i σ (p,ξ)‖ ≤
      (B*(1+knownCritical n α 0)*Real.exp (L*knownCritical n α 0/2)) *
        (((1+colSq p.1.1+colSq p.1.2)^2 * Real.exp (L*(colSq p.1.1+colSq p.1.2)/2)) *
          (p.2.1^(s L).re * 1) * ξ^((exponent ν L).re-1)) := by
  have h₁ := lossFactor_mem n hα ψ i p (Ioc_subset_Icc_self hx)
  have h₂ := lossPhase_exp n hα i hσ p (Ioc_subset_Icc_self hx) ht hr
    (Ioc_subset_Icc_self hξ)
  have h₃ : ‖(L:ℂ)-ξ‖ ^ i ≤ 1 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hξ.2)]
    exact pow_le_one₀ (sub_nonneg.mpr hξ.2) ((sub_le_self L hξ.1.le).trans hL.le)
  have hB := (norm_nonneg _).trans hb
  have hxp := hx.1
  have hξp := hξ.1
  have hc := (critical_positive n hα 0).le
  simp only [lossAtom,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₁.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.norm_cpow_eq_rpow_re_of_pos hξ.1,
    Complex.sub_re,Complex.one_re,norm_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁.2 (by positivity))
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) h₃
      (by positivity) (by positivity)) h₂ (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Absolute convergence before integrating the lag, for either sign and both powers. -/
theorem lossAtom_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hL : L ∈ Ioo D 1)
    (hs : -1 < (s L).re) (hω : 0 < (exponent ν L).re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => A s w L p.1 p.2) (Icc 0 D ×ˢ Icc 0 v))
    (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) :
    Integrable (lossAtom n hα ψ s w ν L i σ)
      ((lossLaw (n+2) v).prod (volume.restrict (Ioc (0:ℝ) D))) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D)
    (show -1 < (exponent ν L).re-1 by linarith)).1
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v) hs).1
  have h₃ := integrable_const (μ := (volume.restrict (Ioc (0:ℝ) 1)).prod
    (volume.restrict (Ioc (0:ℝ) 1))) (1:ℝ)
  have h₄ := poly_exp_cols_integrable (k := n+2) hL.2 2
  refine (((h₄.mul_prod (h₂.mul_prod h₃)).mul_prod h₁).const_mul
    (B*(1+knownCritical n α 0)*Real.exp (L*knownCritical n α 0/2))).mono'
    (atom_measurable n hα ψ hD.1.le hv.1.le hc ν i σ) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lossLaw_mem (n+2) v),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hξ
  exact atom_norm n hα ψ hL.2 ν i hσ p.1 ⟨hp.1.1,hp.1.2.trans hv.2.le⟩
    (Ioc_subset_Icc_self hp.2.1) (Ioc_subset_Icc_self hp.2.2)
    ⟨hξ.1,hξ.2.trans hL.1.le⟩ (hB (p.2,p.1.2.1) ⟨Ioc_subset_Icc_self hξ,
      Ioc_subset_Icc_self hp.1⟩)

theorem lossTerm_eq (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (s : ℂ → ℂ) (w : ℂ → ℕ → ℝ → ℂ) (ν : ℝ) (hD : 0 ≤ D)
    (z : ℂ) (i : ℕ) (σ : ℝ) (p : Columns (n+2) × ℝ × ℝ × ℝ) :
    lossTerm n hα ψ s w ν D z i σ p =
      ∫ ξ in Ioc (0:ℝ) D, lossAtom n hα ψ s w ν z i σ (p,ξ) := by
  unfold lossTerm Ji lossAtom
  rw [intervalIntegral.integral_of_le hD,← integral_const_mul]

/-- Absolute convergence of each of the four terms in the positive representation. -/
theorem lossTerm_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hD : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hL : L ∈ Ioo D 1)
    (hs : -1 < (s L).re) (hω : 0 < (exponent ν L).re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => A s w L p.1 p.2) (Icc 0 D ×ˢ Icc 0 v))
    (i : ℕ) (hσ : σ ∈ Icc (-1:ℝ) 1) :
    Integrable (lossTerm n hα ψ s w ν D L i σ) (lossLaw (n+2) v) := by
  refine (lossAtom_integrable n hα ψ hD hv hL hs hω hc i hσ).integral_prod_left.congr ?_
  exact ae_of_all _ fun p => (lossTerm_eq n hα ψ s w ν hD.1.le L i σ p).symm

end CLRT.ABC
