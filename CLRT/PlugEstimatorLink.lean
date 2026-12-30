module

public import CLRT.PlugEstimator
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Raw (row_statistic designEquiv designRoot designRoot_symm designRoot_sq columnMatrix blocks)
variable {n k N m : ℕ} {β₀ γ : ℝ}
open Plug (scatter pd)

section Frame
variable (Z : Matrix (Fin (k+m)) (Fin k) ℝ) (hz : Function.Injective Z.mulVec)
    (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
include hz hH

theorem frame_whitens (β₀ : ℝ) (hm : 0 < m) (Y : Columns (k+m))
    (hr : scatter (adapt β₀ H Y).2 ∈ pd) :
    let C := plugFrame β₀ hm _ hr
    (columnMatrix C)ᵀ * estimate Z Y * columnMatrix C = 1 := by
  intro C
  have he : scatter (blocks H (Raw.B C _ Y)).2 = (m:ℝ) • Plug.Id2 :=
    (observe_plugin β₀ hm H Y hr).2
  rw [←estimated_transform,estimate_eq Z hz H hH,he]
  have h : symmetric ((m:ℝ) • Plug.Id2) = (m:ℝ) • (1 : Raw.Cov) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmetric,Plug.Id2]
  rw [h,inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)]

theorem estimate_posDef (β₀ : ℝ) (hm : 0 < m) (Y : Columns (k+m))
    (hr : scatter (adapt β₀ H Y).2 ∈ pd) : (estimate Z Y).PosDef := by
  let C := plugFrame β₀ hm _ hr
  have hi : IsUnit (columnMatrix C)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr (Raw.columnMatrix_unit C))
  have he := Raw.unwhiten_covariance (frame_whitens Z hz H hH β₀ hm Y hr)
  rw [←he]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit hi)

theorem nonsingular (β₀ : ℝ) (hm : 2 ≤ m) (p : Param k) :
    ∀ᵐ Y ∂law Z p, scatter (adapt β₀ H Y).2 ∈ pd := by
  obtain ⟨C,hc,h₁,h₂,hC⟩ := positive_whitening _ p.2.2.2 β₀
  subst β₀
  have ho : MeasurePreserving (Raw.observe C H) (law Z p)
      ((structuralLaw C k (p.1,designEquiv Z hz p.2.1)).prod (columnsLaw 0 0)) := by
    refine ⟨(Raw.observe C H).measurable,?_⟩
    rw [law,Raw.samplingLaw_eq _ p.2.2.2 C hC]
    exact Raw.rawLaw_observe _ _ _ _ hH _
  filter_upwards [ho.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (scatter_pd hm))] with Y hY
  rw [inverse_action,action,Plug.upper_scatter]
  exact Plug.transport_pd hY (inv_pos.mpr h₁) (inv_pos.mpr h₂) _

theorem observe_reject_eq {Ω : Raw.Cov} (C D : Coordinates) (h : C.β₀ = D.β₀)
    (hC : (columnMatrix C)ᵀ * Ω * columnMatrix C = 1)
    (hD : (columnMatrix D)ᵀ * Ω * columnMatrix D = 1) (Y : Columns (k+m)) (φ : Test Data) :
    (asTest φ k).reject (Raw.statistics D Z Y) = (asTest φ k).reject (Raw.statistics C Z Y) := by
  obtain ⟨s,t,hs,ht,he⟩ := Raw.B_signs C D h hC hD
  rw [statistics_eq Z hz H hH,statistics_eq Z hz H hH,Raw.observe_fst,Raw.observe_fst,he]
  simp only [rotate_smul,Pi.smul_apply]
  let p := (Raw.observe C H Y).1
  change (asTest φ k).reject (s • p.1,t • p.2) = (asTest φ k).reject (p.1,p.2)
  have hs' := sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2 = 1^2 by simpa using hs)
  have ht' := sq_eq_sq_iff_eq_or_eq_neg.mp (show t^2 = 1^2 by simpa using ht)
  rcases hs' with rfl|rfl <;> rcases ht' with rfl|rfl <;>
    simp [(separate_signs φ _ _).1,(separate_signs φ _ _).2]

end Frame


/-- `sec:plugin` and `sec:gram`. The decision in Theorem 4 agrees
almost surely, for every allowed parameter, with substituting
Yᵀ(I−P_Z)Y/m into the known-covariance procedure. The conclusion holds
simultaneously for every valid choice of column signs. -/
theorem estimator_agreement (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (p : Param (n+1)) :
    ∀ᵐ Y ∂law Z p, (estimate Z Y).PosDef ∧
    ∀ C : Coordinates, C.β₀ = β₀ → (columnMatrix C)ᵀ * estimate Z Y * columnMatrix C = 1 →
    ∀ γ : ℝ, ∀ hγ : γ ∈ Ioo (0:ℝ) 1,
      (rawRule (n:=n) (m:=m) β₀ H hγ).reject Y =
        (Raw.onSample C Z (levelRule hγ n)).reject Y := by
  have hm' : 0 < m := by omega
  filter_upwards [nonsingular Z hz H hH β₀ hm p] with Y hr
  refine ⟨estimate_posDef Z hz H hH β₀ hm' Y hr,?_⟩
  intro C hc hC γ hγ
  let D := plugFrame β₀ hm' _ hr
  have hd : (columnMatrix D)ᵀ * estimate Z Y * columnMatrix D = 1 :=
    frame_whitens Z hz H hH β₀ hm' Y hr
  change (asTest (levelRule hγ n) _).reject (PlugSize.plugin (adapt β₀ H Y)) =
    (asTest (levelRule hγ n) _).reject (Raw.statistics C Z Y)
  rw [observe_reject_eq Z hz H hH D C (show D.β₀ = C.β₀ from hc.symm) hd hC,
    statistics_eq Z hz H hH]
  exact congrArg _ (observe_plugin β₀ hm' H Y hr).1.symm

end CLRT.PlugRaw
