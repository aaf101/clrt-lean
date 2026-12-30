module

public import CLRT.PlugRawAngle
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


/-- Theorem 4, one instrument, `sec:plugone`. Weak improvement
over the entire covariance model forces almost sure equality of
rejection probabilities at every parameter. -/
theorem one_unique (Z : Matrix (Fin (1+m)) (Fin 1) ℝ) (hz : Function.Injective Z.mulVec)
    (β₀ : ℝ) (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0)
    (hm : 0 < m) (hγ : γ ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (1+m)))
    (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ (rawRule (n := 0) (m := m) β₀ H hγ))
    (p : Param 1) :
    ψ.reject =ᵐ[law Z p] (rawRule (n := 0) (m := m) β₀ H hγ).reject := by
  let φ := rawRule (n := 0) (m := m) β₀ H hγ
  obtain ⟨hn,ha⟩ := (weaklyImproves_iff _ _ _ _).mp hw
  obtain ⟨v,hv,hrot⟩ := one_axis Z hz H hH
  let u := Z.mulVec v
  let j : Fin (1+m) := ⟨0,by omega⟩
  let τ := PlugOne.ratio u (PlugOne.angleCut m hγ)
  have he : (onCenter β₀ φ).reject =ᵐ[columnsLaw 0 0] τ.reject :=
    rawRatio β₀ H u hrot hm hγ
  have hs (a σ : ℝ) (hσ : 0 < σ) :
      ∃ q : Param 1, q.1 = β₀+a ∧
        power (law Z) φ q = power (PlugOne.law u u) τ (a,σ) ∧
        power (law Z) ψ q = power (PlugOne.law u u) (onCenter β₀ ψ) (a,σ) := by
    obtain ⟨q,hq,_,hL⟩ := submodel Z β₀ v a hσ
    refine ⟨q,hq,?_,?_⟩
    · rw [power_center Z β₀,hL]
      exact integral_congr_ae ((PlugOne.law_ac j u u a hσ).ae_le he)
    · rw [power_center Z β₀,hL]
      rfl
  have hr : (onCenter β₀ ψ).reject =ᵐ[columnsLaw 0 0] τ.reject := by
    apply PlugOne.ratio_unique j u u hv (PlugOne.angleCut_mem hm hγ)
    · intro σ hσ
      obtain ⟨q,hq,h₁,h₂⟩ := hs 0 σ hσ
      rw [← h₂,← h₁]
      exact hn q (by simpa using hq)
    · intro σ hσ a h
      obtain ⟨q,hq,h₁,h₂⟩ := hs a σ hσ
      rw [← h₂,← h₁]
      exact ha q (by simp [hq,h])
  have hp : (onCenter β₀ ψ).reject =ᵐ[(law Z p).map (center β₀ (1+m))]
      (onCenter β₀ φ).reject := (center_ac j Z β₀ p).ae_le (hr.trans he.symm)
  filter_upwards [ae_of_ae_map (center β₀ (1+m)).measurable.aemeasurable hp] with Y hY
  simpa only [onCenter,Function.comp_apply,MeasurableEquiv.symm_apply_apply] using hY

/-- The estimated-covariance CLRT with one instrument is admissible for
any index in (0,1). The competing test may use all of the raw data. -/
theorem one_admissible (Z : Matrix (Fin (1+m)) (Fin 1) ℝ) (hz : Function.Injective Z.mulVec)
    (β₀ : ℝ) (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0)
    (hm : 0 < m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    Admissible (law Z) (fun p => p.1 = β₀) (rawRule (n := 0) (m := m) β₀ H hγ) :=
  admissible_of_power_eq _ _ _ fun ψ hw p =>
    integral_congr_ae (one_unique Z hz β₀ H hH hm hγ ψ hw p)

end CLRT.PlugRaw

