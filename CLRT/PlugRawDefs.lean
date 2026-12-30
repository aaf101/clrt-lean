module

public import CLRT.PlugGram
public import CLRT.Sampling
public import CLRT.RawSplit
public import CLRT.Design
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

/-- All coefficients, first stages and positive-definite error covariances. -/
abbrev Param (k : ℕ) := ℝ × (Fin k → ℝ) × {Ω : Raw.Cov // Ω.PosDef}

def law (Z : Matrix (Fin N) (Fin k) ℝ) (p : Param k) :=
  Raw.samplingLaw p.2.2.1 Z (p.1,p.2.1)

def center (β₀ : ℝ) (N : ℕ) : Columns N ≃ᵐ Columns N :=
  Raw.B ⟨β₀,1,1,0,one_ne_zero,one_ne_zero⟩ N

theorem center_apply (β₀ : ℝ) (Y : Columns N) :
    center β₀ N Y = (Y.1 - β₀ • Y.2,Y.2) := by
  simp [center,Raw.B]

def adapt (β₀ : ℝ) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m)) :
    Columns (k+m) ≃ᵐ Columns k × Columns m :=
  (center β₀ (k+m)).trans (Raw.blocks H)

theorem adapt_apply (β₀ : ℝ) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m)) (Y : Columns (k+m)) :
    adapt β₀ H Y = Raw.blocks H (Y.1 - β₀ • Y.2,Y.2) := by
  rw [adapt,MeasurableEquiv.trans_apply,center_apply]

/-- Right multiplication by a two-by-two upper triangular matrix. -/
def upper (x z y : ℝ) (p : Columns k) : Columns k :=
  (x • p.1,z • p.1 + y • p.2)

def action (x z y : ℝ) (p : Columns k × Columns m) :=
  (upper x z y p.1,upper x z y p.2)

def Invar (ψ : Test (Columns k × Columns m)) : Prop :=
  ∀ x z y : ℝ, 0 < x → 0 < y → ∀ p : Columns k × Columns m,
    Plug.scatter p.2 ∈ Plug.pd → ψ.reject (action x z y p) = ψ.reject p

def baseRule (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    Test (Columns (n+1) × Columns m) where
  reject p := (asTest (levelRule hγ n) (n+1)).reject (PlugSize.plugin p)
  measurable := (asTest (levelRule hγ n) (n+1)).measurable.comp (PlugSize.plugin_measurable _ _)
  bounds _ := (asTest (levelRule hγ n) (n+1)).bounds _

def lift (β₀ : ℝ) (H : Vec (k+m) ≃ₗᵢ[ℝ] Vec (k+m))
    (ψ : Test (Columns k × Columns m)) : Test (Columns (k+m)) :=
  ⟨fun Y => ψ.reject (adapt β₀ H Y),ψ.measurable.comp (adapt β₀ H).measurable,fun _ => ψ.bounds _⟩

def rawRule (β₀ : ℝ) (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m)) (hγ : γ ∈ Ioo (0:ℝ) 1) :=
  lift β₀ H (baseRule n m hγ)

end CLRT.PlugRaw

