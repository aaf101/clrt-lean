module

public import CLRT.PlugFlagDefs
public import CLRT.PlugScatter
import CLRT.RotationAverage
import CLRT.Mixture
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging over directions for a signed Gram off-diagonal in `sec:pluglik`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Plug
open Real

open Conditional

variable {k n m : ℕ} {b c t x y α γ : ℝ}


private theorem invariant_tilt (j : Fin k) (a b : ℝ) {u : Fin k → ℝ} (hu : colSq u = 1)
    (τ : Test (Columns k))
    (hr : ∀ (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S T : Fin k → ℝ),
      τ.reject (rotate H S,rotate H T) = τ.reject (S,T)) :
    (∫ p, τ.reject p ∂columnsLaw (a • u) (b • u)) = exp (-(a^2+b^2)/2) *
      ∫ p, τ.reject p * directionalK j a b p ∂columnsLaw 0 0 := by
  let F (v : Fin k → ℝ) (p : Columns k) :=
    τ.reject p * expPair (a • v) (b • v) p
  let E := exp (-(a^2+b^2)/2)
  let P := ∫ p, τ.reject p ∂columnsLaw (a • u) (b • u)
  have he (v : Fin k → ℝ) (hv : colSq v = 1) :
      P = E * ∫ p, F v p ∂columnsLaw 0 0 := by
    apply (RotationAverage.invariant_power τ hr a b u v (hu.trans hv.symm)).trans
    simpa only [E,F,colSq_smul,hv,mul_one,neg_div] using pair_tilt (a • v) (b • v) τ
  have hi : Integrable (Function.uncurry F) ((directions k).prod (columnsLaw 0 0)) := by
    have hm : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F expPair colDot
      exact (τ.measurable.comp measurable_snd).mul (by fun_prop)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun v => τ.mul_integrable (pair_integrable (a • v) (b • v))),?_⟩
    refine (integrable_const (P/E)).congr ?_
    filter_upwards [directions_unit j] with v hv
    change P / E = ∫ p, ‖F v p‖ ∂columnsLaw 0 0
    rw [he v hv,mul_div_cancel_left₀ _ (exp_pos _).ne']
    apply integral_congr_ae
    exact ae_of_all _ fun p => (norm_of_nonneg (show 0 ≤ F v p from
      mul_nonneg (τ.bounds p).1 (exp_pos _).le)).symm
  have hi' := integral_congr_ae (show (fun _ => P) =ᵐ[directions k]
      fun v => E * ∫ p, F v p ∂columnsLaw 0 0 from (directions_unit j).mono he)
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,integral_integral_swap hi] at hi'
  refine hi'.trans (congrArg (E * ·) (integral_congr_ae (ae_of_all _ fun p => ?_)))
  dsimp only [F,directionalK]
  rw [integral_const_mul,←direction_average]
  apply congrArg (τ.reject p * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [expPair,colDot,fitColumn,Pi.smul_apply,smul_eq_mul,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring


private def joint (p : Columns k × Columns m) :=
  (factor (scatter p.1 + scatter p.2), gram p)

private theorem joint_meas (k m : ℕ) : Measurable (joint (k:=k) (m:=m)) :=
  (factor_measurable.comp (((scatter_measurable k).comp measurable_fst).add
    ((scatter_measurable m).comp measurable_snd))).prodMk (gram_measurable k m)

private theorem joint_law (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ((columnsLaw (0:Fin k → ℝ) 0).prod (columnsLaw (0:Fin m → ℝ) 0)).map joint =
      (bartLaw (k+m)).prod (betaLaw k m) := by
  let _ := beta_probability hk hm
  have h : Measurable (fun p : Columns k × Columns m =>
      (gram p,factor (scatter p.1+scatter p.2))) :=
    (gram_measurable k m).prodMk (factor_measurable.comp
      (((scatter_measurable k).comp measurable_fst).add ((scatter_measurable m).comp measurable_snd)))
  rw [← Measure.prod_swap (μ:=betaLaw k m) (ν:=bartLaw (k+m)),← gram_joint hk hm,Measure.map_map measurable_swap h]
  rfl

theorem flag_integrable (hk : 2 ≤ k) (hm : 2 ≤ m) (j : Fin k) (a b : ℝ) :
    Integrable (fun p => flag j a b p.1 p.2) ((bartLaw (k+m)).prod (betaLaw k m)) := by
  rw [← joint_law hk hm]
  apply (integrable_map_measure (flag_measurable j a b).aestronglyMeasurable
    (joint_meas k m).aemeasurable).mpr
  apply ((directionalK_integrable j a b).comp_fst _).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (scatter_pd hm)] with p hp
  exact (flag_eval j a b p hp).symm

private def onGram (k m : ℕ) (τ : Test Mat) : Test (Columns k × Columns m) :=
  ⟨fun p => τ.reject (gram p),τ.measurable.comp (gram_measurable k m), fun _ => τ.bounds _⟩

private def slice (k : ℕ) (τ : Test Mat) (r : Columns m) : Test (Columns k) :=
  ⟨fun p => (onGram k m τ).reject (p,r),
    (onGram k m τ).measurable.comp (measurable_id.prodMk measurable_const),
    fun _ => τ.bounds _⟩

private theorem slice_inv (τ : Test Mat) (r : Columns m)
    (H : Vec k ≃ₗᵢ[ℝ] Vec k) (S T : Fin k → ℝ) :
    (slice k τ r).reject (rotate H S,rotate H T) = (slice k τ r).reject (S,T) := by
  have he (v : Fin k → ℝ) : colSq (rotate H v) = colSq v := by
    simpa only [colSq,sq,colDot] using rotate_dot H v v
  simp only [slice,onGram,gram,scatter,he,rotate_dot]


theorem flag_test_integrable (hk : 2 ≤ k) (hm : 2 ≤ m) (j : Fin k) (a b : ℝ)
    (τ : Test Mat) : Integrable (fun p => τ.reject p.2 * flag j a b p.1 p.2)
      ((bartLaw (k+m)).prod (betaLaw k m)) := by
  let test : Test (Mat × Mat) :=
    ⟨fun p => τ.reject p.2,τ.measurable.comp measurable_snd,fun _ => τ.bounds _⟩
  exact test.mul_integrable (flag_integrable hk hm j a b)

/-- Appendix `eq:flaglik`. The full conditional likelihood in the projected Gram
coordinates, preserving the sign of the off-diagonal. -/
theorem flaglik (hk : 2 ≤ k) (hm : 2 ≤ m) (j : Fin k) (a b : ℝ)
    {u : Fin k → ℝ} (hu : colSq u = 1) (τ : Test Mat) :
    (∫ p, τ.reject (gram p) ∂(columnsLaw (a • u) (b • u)).prod (columnsLaw (0:Fin m → ℝ) 0)) =
      exp (-(a^2+b^2)/2) *
        ∫ q, ∫ K, τ.reject K * flag j a b q K ∂betaLaw k m ∂bartLaw (k+m) := by
  let _ := beta_probability hk hm
  have hw : Measurable (fun p : Mat × Mat => τ.reject p.2 * flag j a b p.1 p.2) :=
    (τ.measurable.comp measurable_snd).mul (flag_measurable j a b)
  have hh : (∫ q, ∫ K, τ.reject K * flag j a b q K ∂betaLaw k m ∂bartLaw (k+m)) =
      ∫ p, τ.reject (gram p) * directionalK j a b p.1
        ∂(columnsLaw (0:Fin k → ℝ) 0).prod (columnsLaw (0:Fin m → ℝ) 0) := by
    rw [←integral_prod _ (flag_test_integrable hk hm j a b τ),← joint_law hk hm,
      integral_map_of_stronglyMeasurable (joint_meas k m) hw.stronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (scatter_pd hm)] with p hp
    exact congrArg (τ.reject (gram p) * ·) (flag_eval j a b p hp)
  have hi := (onGram k m τ).mul_integrable ((directionalK_integrable j a b).comp_fst
    (columnsLaw (0:Fin m → ℝ) 0))
  rw [hh]
  change (∫ p, (onGram k m τ).reject p ∂(columnsLaw (a • u) (b • u)).prod
      (columnsLaw (0:Fin m → ℝ) 0)) = _ * ∫ p, (onGram k m τ).reject p * directionalK j a b p.1
        ∂(columnsLaw (0:Fin k → ℝ) 0).prod (columnsLaw (0:Fin m → ℝ) 0)
  rw [integral_prod_symm _ ((onGram k m τ).integrable _),
    integral_prod_symm _ hi,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r => invariant_tilt j a b hu
    (slice k τ r) (slice_inv τ r))

end CLRT.Plug
