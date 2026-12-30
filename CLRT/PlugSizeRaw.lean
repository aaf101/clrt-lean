module

public import CLRT.PlugSizeRawNull
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recalibration and size in the full experiment in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Real

open Raw (columnMatrix designEquiv)
open Matrix

variable {k n m N : ℕ} {b c t x y α β₀ γ : ℝ}

variable (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (designEquiv Z hz v) 0)
    (hm : 2 ≤ m)


def rawSizeCurve (γ : ℝ) := rawSize Z β₀ (rawRule β₀ H (PlugSize.index γ).2)

theorem rawSizeCurve_at (hγ : γ ∈ Ioo (0:ℝ) 1) :
    rawSizeCurve Z β₀ H γ = rawSize Z β₀ (rawRule β₀ H hγ) := by
  have he : (fun p : PlugSize.Index => rawSize Z β₀ (rawRule β₀ H p.2)) (PlugSize.index γ) =
      (fun p : PlugSize.Index => rawSize Z β₀ (rawRule β₀ H p.2)) ⟨γ,hγ⟩ :=
    congrArg (fun p : PlugSize.Index => rawSize Z β₀ (rawRule β₀ H p.2)) (PlugSize.index_of_mem hγ)
  exact he

include hH hm

/-- Equality of the raw nuisance supremum and the common curve depending
only on the two sample dimensions. -/
theorem rawSizeCurve_eq : rawSizeCurve Z β₀ H = PlugSize.size n m := by
  funext γ
  change rawSize Z β₀ _ = _
  rw [rawSize_eq Z hz β₀ H hH hm (PlugSize.index γ).2, PlugSize.size_eq n m (PlugSize.index γ).2]
  rfl

theorem rawSizeCurve_continuous :
    ContinuousOn (rawSizeCurve Z β₀ H) (Ioo 0 1) := by
  rw [rawSizeCurve_eq Z hz β₀ H hH hm]
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact PlugSize.size_continuous n m'

theorem rawSizeCurve_strictMono :
    StrictMonoOn (rawSizeCurve Z β₀ H) (Ioo 0 1) := by
  rw [rawSizeCurve_eq Z hz β₀ H hH hm]
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact PlugSize.size_strictMono n m'

theorem rawSizeCurve_zero :
    Tendsto (rawSizeCurve Z β₀ H) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [rawSizeCurve_eq Z hz β₀ H hH hm]
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact PlugSize.size_tendsto_zero n m'

theorem rawSize_exceeds (hγ : γ ∈ Ioo (0:ℝ) 1) :
    γ < rawSize Z β₀ (rawRule β₀ H hγ) := by
  rw [rawSize_eq Z hz β₀ H hH hm hγ]
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact PlugSize.size_exceeds n m' hγ

theorem no_level_improvement (hα : α ∈ Ioo (0:ℝ) 1) {ψ : Test (Columns ((n+1)+m))}
    (hl : Level (law Z) (fun p => p.1 = β₀) α ψ) :
    ¬ WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ (rawRule β₀ H hα) := by
  intro hw
  have h := size_le Z β₀ hl
  rw [weak_size Z β₀ hw] at h
  exact (rawSize_exceeds Z hz β₀ H hH hm hα).not_ge h

theorem raw_recalibration (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃! γ, γ ∈ Ioo (0:ℝ) α ∧ rawSizeCurve Z β₀ H γ = α := by
  rw [rawSizeCurve_eq Z hz β₀ H hH hm]
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact PlugSize.recalibration_unique n m' hα

/-- At a recalibrated index every weak improvement has the same exact
size, and the two tests agree in power at every null. -/
theorem recalibrated_sizes (hγ : γ ∈ Ioo (0:ℝ) 1)
    (hs : PlugSize.size n m γ = α) {ψ : Test (Columns ((n+1)+m))}
    (hw : WeaklyImproves (law Z) (fun p => p.1 = β₀) ψ (rawRule β₀ H hγ)) :
    rawSize Z β₀ (rawRule β₀ H hγ) = α ∧ rawSize Z β₀ ψ = α ∧
      ∀ v Ω, power (law Z) ψ (β₀,v,Ω) = power (law Z) (rawRule β₀ H hγ) (β₀,v,Ω) := by
  have h := (rawSize_eq Z hz β₀ H hH hm hγ).trans hs
  exact ⟨h,(weak_size Z β₀ hw).trans h,weak_ties Z β₀ hw⟩

end CLRT.PlugRaw
