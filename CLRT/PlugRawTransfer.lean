module

public import CLRT.PlugRawCoord
public import CLRT.PlugScatterLaw
public import CLRT.PlugAlgebra
public import CLRT.PolarReorderDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}

open Raw (columnMatrix designEquiv)

/-- The full-rank region needed for invariance has central probability
one for a residual block with at least two rows. -/
theorem scatter_pd (hm : 2 ≤ m) :
    ∀ᵐ p ∂columnsLaw (0:Fin m → ℝ) 0, Plug.scatter p ∈ Plug.pd := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp : ∀ᵐ q ∂Plug.bartLaw (n+2), q ∈ Plug.positive := by
    unfold Plug.bartLaw
    rw [show n+2-1 = n+1 by omega]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Polar.chi_positive (n+1)),
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae (Polar.chi_positive n))] with q h₁ h₂
    exact ⟨h₁,h₂⟩
  have hc : MeasurePreserving Plug.coords (columnsLaw 0 0) (Plug.bartLaw (n+2)) :=
    ⟨Plug.coords_measurable _,Plug.coords_law _⟩
  filter_upwards [hc.quasiMeasurePreserving.ae hp] with p h
  rw [← Plug.bart_coords]
  exact Plug.bart_mem h

theorem transfer (Z : Matrix (Fin (k+m)) (Fin k) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (p : Param k) {C : Coordinates} (hc : C.β₀ = β₀)
    (h₁ : 0 < C.r₁) (h₂ : 0 < C.r₂) (hC : (columnMatrix C)ᵀ * p.2.2.1 * columnMatrix C = 1)
    (ψ : Test (Columns k × Columns m)) (hi : Invar ψ) :
    power (law Z) (lift β₀ H ψ) p =
      ∫ q, ψ.reject q ∂(structuralLaw C k (p.1,designEquiv Z hz p.2.1)).prod (columnsLaw 0 0) := by
  subst β₀
  have ho : MeasurePreserving (Raw.observe C H) (law Z p)
      ((structuralLaw C k (p.1,designEquiv Z hz p.2.1)).prod (columnsLaw 0 0)) := by
    refine ⟨(Raw.observe C H).measurable,?_⟩
    rw [law,Raw.samplingLaw_eq _ p.2.2.2 C hC]
    exact Raw.rawLaw_observe _ _ _ _ hH _
  rw [← ho.map_eq,integral_map_of_stronglyMeasurable ho.measurable
    ψ.measurable.stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ho.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (scatter_pd hm))] with Y hY
  change ψ.reject (adapt _ _ Y) = _
  rw [inverse_action]
  exact hi _ _ _ (by positivity) (by positivity) _ hY

theorem oriented (j : Fin k) (C : Coordinates) (β : ℝ) (v : Fin k → ℝ) :
    ∃ a b : ℝ, ∃ u : Fin k → ℝ, colSq u = 1 ∧
      (a ≠ 0 ↔ β ≠ C.β₀ ∧ v ≠ 0) ∧ structuralLaw C k (β,v) =
        columnsLaw (a • u) (b • u) := by
  by_cases hv : v = 0
  · refine ⟨0,0,Pi.single j 1,?_,by simp [hv],?_⟩
    · simp [colSq,Pi.single_apply,ite_pow]
    · simp [structuralLaw,hv]
  refine ⟨C.a β (strength v),C.b β (strength v),direction v,direction_unit hv,?_,?_⟩
  · rw [C.identified_iff,ne_eq,strength_zero_iff]
    exact and_comm
  · have hp : strength v ≠ 0 := mt (strength_zero_iff _).mp hv
    have he : strength v • direction v = v := smul_inv_smul₀ hp v
    simp only [structuralLaw,Coordinates.a,Coordinates.b,mul_assoc,
      mul_comm (strength v),mul_smul,he]

/-- The standardized means are common to every invariant comparison.
Only non-null coefficients paired with nonzero first stages yield a
nonzero mean of the first standardized column. -/
theorem power_eq (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (p : Param (n+1)) :
    ∃ a b : ℝ, ∃ u : Fin (n+1) → ℝ, colSq u = 1 ∧
      (a ≠ 0 ↔ p.1 ≠ β₀ ∧ p.2.1 ≠ 0) ∧ ∀ ψ : Test (Columns (n+1) × Columns m),
      Invar ψ → power (law Z) (lift β₀ H ψ) p =
        ∫ q, ψ.reject q ∂(columnsLaw (a • u) (b • u)).prod (columnsLaw 0 0) := by
  obtain ⟨C,hc,h₁,h₂,hC⟩ := positive_whitening _ p.2.2.2 β₀
  obtain ⟨a,b,u,hu,ha,he⟩ := oriented 0 C p.1 (designEquiv Z hz p.2.1)
  simp only [hc,ne_eq,map_eq_zero_iff _ (designEquiv Z hz).injective] at ha
  refine ⟨a,b,u,hu,ha,?_⟩
  intro ψ hi
  rw [transfer Z hz β₀ H hH hm p hc h₁ h₂ hC ψ hi,he]

end CLRT.PlugRaw

