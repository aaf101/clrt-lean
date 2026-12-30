module

public import CLRT.PlugRawAC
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


/-- Every first-column mean and positive scale occurs in a submodel with
the second column fixed. The same first stage is used throughout. -/
theorem submodel (Z : Matrix (Fin N) (Fin k) ℝ) (β₀ : ℝ) (v : Fin k → ℝ)
    (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ p : Param k, p.1 = β₀+a ∧ p.2.1 = v ∧
      (law Z p).map (center β₀ N) = PlugOne.law (Z.mulVec v) (Z.mulVec v) (a,σ) := by
  let C : Coordinates := ⟨β₀,σ⁻¹,1,0,inv_ne_zero hσ.ne',one_ne_zero⟩
  obtain ⟨Ω,hΩ⟩ := covariance_of C
  refine ⟨(β₀+a,v,Ω),rfl,rfl,?_⟩
  rw [law,Raw.samplingLaw_eq _ Ω.2 C hΩ,Raw.rawLaw,
    Measure.map_map (center β₀ N).measurable (by exact measurable_const.add (Raw.B C N).symm.measurable),
    PlugOne.law_eq _ _ _ hσ]
  congr 1
  funext Y
  rw [Function.comp_apply,center_apply]
  simp [C,Raw.B,add_smul,smul_add]
  abel

def onCenter (β₀ : ℝ) (ψ : Test (Columns N)) : Test (Columns N) :=
  ⟨ψ.reject ∘ (center β₀ N).symm,ψ.measurable.comp (center β₀ N).symm.measurable,
    fun _ => ψ.bounds _⟩

theorem power_center (Z : Matrix (Fin N) (Fin k) ℝ) (β₀ : ℝ) (ψ : Test (Columns N))
    (p : Param k) :
    power (law Z) ψ p =
      ∫ q, (onCenter β₀ ψ).reject q ∂(law Z p).map (center β₀ N) := by
  rw [integral_map_of_stronglyMeasurable (center β₀ N).measurable
    (onCenter β₀ ψ).measurable.stronglyMeasurable]
  simp [power,onCenter]

end CLRT.PlugRaw

