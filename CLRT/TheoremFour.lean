module

public import CLRT.PlugComparison
public import CLRT.PlugRaw
public import CLRT.PlugSizeRawPower
import Mathlib.Tactic.Linarith

/-! The admissibility classification in `thm:estimated` on the original
observations. A parameter contains the coefficient, the first stage
and a positive-definite covariance matrix. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped MatrixOrder

namespace CLRT.PlugRaw
variable {k m n : ℕ} {γ α : ℝ}

/-- Equality at all nulls and all unidentified alternatives, strict
improvement everywhere else. -/
structure Comparison (Z : Matrix (Fin (k+m)) (Fin k) ℝ) (β₀ : ℝ)
    (ψ φ : Test (Columns (k+m))) : Prop where
  binary : ψ.Binary
  tie : ∀ p : Param k, p.1 = β₀ ∨ p.2.1 = 0 → power (law Z) ψ p = power (law Z) φ p
  strict : ∀ p : Param k, p.1 ≠ β₀ → p.2.1 ≠ 0 → power (law Z) φ p < power (law Z) ψ p

theorem Comparison.dominates {Z : Matrix (Fin (k+m)) (Fin k) ℝ} {β₀ : ℝ}
    {ψ φ : Test (Columns (k+m))} (h : Comparison Z β₀ ψ φ) (hk : 0 < k) :
    Dominates (law Z) (fun p => p.1 = β₀) ψ φ := by
  constructor
  · rw [weaklyImproves_iff]
    refine ⟨fun p hp => (h.tie p (Or.inl hp)).le,?_⟩
    intro p hp
    by_cases hv : p.2.1 = 0
    · exact (h.tie p (Or.inr hv)).symm.le
    exact (h.strict p hp hv).le
  · let p : Param k := (β₀+1,fun _ => 1,⟨1,PosDef.one⟩)
    have hp : p.1 ≠ β₀ := (lt_add_one β₀).ne'
    have hv : p.2.1 ≠ 0 := fun he => one_ne_zero (congrFun he ⟨0,hk⟩)
    refine ⟨p,?_⟩
    simp only [risk,hp,↓reduceIte]
    exact sub_lt_sub_left (h.strict p hp hv) _


/-- `thm:estimated`. One binary decision on the full sample is selected
before β, π and Ω, preserving the entire null rejection function. -/
theorem improvement (Z : Matrix (Fin ((n+2)+m)) (Fin (n+2)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+2)+m) ≃ₗᵢ[ℝ] Vec ((n+2)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ ψ : Test (Columns ((n+2)+m)),
      Comparison Z β₀ ψ (rawRule (n:=n+1) (m:=m) β₀ H hγ) := by
  obtain ⟨τ,hb,hi,hτ⟩ := Plug.binary_improvement n hm hγ
  have hf := base_invar (n+1) (show 0 < m by omega) hγ
  refine ⟨lift β₀ H τ,fun Y => hb _,?_,?_⟩
  · intro p hp
    obtain ⟨a,b,u,hu,ha,he⟩ := power_eq Z hz β₀ H hH hm p
    have hz₀ : a = 0 := by
      by_contra hh
      exact hp.elim (ha.mp hh).1 (ha.mp hh).2
    rw [rawRule,he τ hi,he _ hf]
    exact (hτ a b u hu).1 hz₀
  · intro p hp hv
    obtain ⟨a,b,u,hu,ha,he⟩ := power_eq Z hz β₀ H hH hm p
    rw [rawRule,he τ hi,he _ hf]
    exact (hτ a b u hu).2 (ha.mpr ⟨hp,hv⟩)

/-- `thm:estimated`. At every nominal index and every full-rank design,
the plug-in CLRT is inadmissible among all measurable randomized tests
if and only if there are at least two instruments. -/
theorem theorem_four (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ)
    (H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0)
    (hm : 2 ≤ m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    (¬ Admissible (law Z) (fun p => p.1 = β₀) (rawRule (n:=n) (m:=m) β₀ H hγ)) ↔
      2 ≤ n+1 := by
  cases n with
  | zero =>
    have h := one_admissible Z hz β₀ H hH (by omega) hγ
    exact iff_of_false (not_not.mpr h) (by omega)
  | succ n =>
    obtain ⟨ψ,hψ⟩ := improvement Z hz β₀ H hH hm hγ
    exact iff_of_true (fun h => h ⟨ψ,hψ.dominates (by omega)⟩) (by omega)

/-- The row coordinates needed to compute the plug-in statistic exist
for every admissible instrument matrix and do not use Ω or γ. -/
theorem on_sample (Z : Matrix (Fin ((n+1)+m)) (Fin (n+1)) ℝ)
    (hz : Function.Injective Z.mulVec) (β₀ : ℝ) (hm : 2 ≤ m) :
    ∃ H : Vec ((n+1)+m) ≃ₗᵢ[ℝ] Vec ((n+1)+m),
      (∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0) ∧
      ∀ γ : ℝ, ∀ hγ : γ ∈ Ioo (0:ℝ) 1,
      ((¬ Admissible (law Z) (fun p => p.1 = β₀) (rawRule (n:=n) (m:=m) β₀ H hγ)) ↔
        2 ≤ n+1) := by
  obtain ⟨H,hH⟩ := Raw.row_rotation Z hz
  exact ⟨H,hH,fun _ hγ => theorem_four Z hz β₀ H hH hm hγ⟩

end CLRT.PlugRaw
