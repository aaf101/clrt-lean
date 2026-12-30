module

public import CLRT.PlugRawTransfer
public import CLRT.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power comparisons for arbitrary full-sample tests in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Real

open Raw (columnMatrix designEquiv)
open Matrix

variable {k n m N : ℕ} {b c t x y α β₀ γ : ℝ}


abbrev Cov := {Ω : Raw.Cov // Ω.PosDef}

section FullPower

variable (Z : Matrix (Fin N) (Fin k) ℝ) (β₀ : ℝ)

/-- The nuisance supremum is taken over the entire first stage and
all positive-definite covariance matrices. -/
def rawSize (τ : Test (Columns N)) :=
  sSup (range (fun q : (Fin k → ℝ) × Cov => power (law Z) τ (β₀,q)))

theorem level_of_size {τ : Test (Columns N)} (hs : rawSize Z β₀ τ = α) :
    Level (law Z) (fun p => p.1 = β₀) α τ := by
  rintro ⟨β,q⟩ (h : β = β₀)
  subst β
  rw [←hs]
  refine le_csSup ⟨1,?_⟩ (mem_range_self q)
  rintro _ ⟨p,rfl⟩
  exact (power_mem (law Z) τ _).2

theorem size_le {τ : Test (Columns N)}
    (hτ : Level (law Z) (fun p => p.1 = β₀) α τ) : rawSize Z β₀ τ ≤ α := by
  have hx : Nonempty Cov := ⟨⟨1,PosDef.one⟩⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩
  exact hτ _ rfl

theorem continuous_beta (τ : Test (Columns N)) (v : Fin k → ℝ) (Ω : Cov) :
    Continuous (fun β => power (law Z) τ (β,v,Ω)) := by
  obtain ⟨C,_,hc⟩ := Raw.whitening Ω.val Ω.property 0
  let σ : Test (Columns N) := ⟨τ.reject ∘ (Raw.B C N).symm,
    τ.measurable.comp (Raw.B C N).symm.measurable,fun _ => τ.bounds _⟩
  have he (β : ℝ) : power (law Z) τ (β,v,Ω) =
      power (structuralLaw C N) σ (β,Z.mulVec v) := by
    unfold power law structuralLaw
    rw [Raw.samplingLaw_eq _ Ω.property C hc]
    change _ = ∫ p, σ.reject p ∂(columnsLaw ((C.r₁ * (β-C.β₀)) • Z.mulVec v)
      ((C.r₂ + C.r₃ * (β-C.β₀)) • Z.mulVec v))
    have hm := Raw.rawLaw_map_B C Z (β,v)
    dsimp only at hm
    rw [←hm,integral_map_of_stronglyMeasurable (Raw.B C N).measurable
      σ.measurable.stronglyMeasurable]
    simp only [σ,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  simp_rw [he]
  exact continuous_structural C σ _

variable {φ ψ : Test (Columns N)}

theorem null_lower
    (ha : ∀ p, p.1 ≠ β₀ → power (law Z) φ p ≤ power (law Z) ψ p)
    (v : Fin k → ℝ) (Ω : Cov) :
    power (law Z) φ (β₀,v,Ω) ≤ power (law Z) ψ (β₀,v,Ω) := by
  exact le_of_tendsto_of_tendsto
    ((continuous_beta Z φ v Ω).continuousAt.continuousWithinAt (s:={β₀}ᶜ))
    ((continuous_beta Z ψ v Ω).continuousAt.continuousWithinAt (s:={β₀}ᶜ))
    (eventually_mem_nhdsWithin.mono fun β hβ => ha (β,v,Ω) hβ)

theorem weak_ties
    (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ φ)
    (v : Fin k → ℝ) (Ω : Cov) :
    power (law Z) ψ (β₀,v,Ω) = power (law Z) φ (β₀,v,Ω) := by
  obtain ⟨hn,ha⟩ := (weaklyImproves_iff _ _ ψ φ).mp hw
  exact le_antisymm (hn _ rfl) (null_lower Z β₀ ha v Ω)

theorem weak_size
    (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ φ) :
    rawSize Z β₀ ψ = rawSize Z β₀ φ := by
  have he : (fun q : (Fin k → ℝ) × Cov => power (law Z) ψ (β₀,q)) =
      (fun q : (Fin k → ℝ) × Cov => power (law Z) φ (β₀,q)) := by
    funext q; exact weak_ties Z β₀ hw _ _
  rw [rawSize,rawSize,he]

theorem weak_zero
    (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ φ) (β : ℝ) (Ω : Cov) :
    power (law Z) ψ (β,0,Ω) = power (law Z) φ (β,0,Ω) := by
  have he : law Z (β,0,Ω) = law Z (β₀,0,Ω) := by simp [law,Raw.samplingLaw]
  simpa only [power,he] using weak_ties Z β₀ hw 0 Ω

end FullPower
end CLRT.PlugRaw
