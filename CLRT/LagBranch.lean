module

public import CLRT.CriticalBoundaryAmplitude

/-!
# The two domains used by the lag integrals in `eq:ABC`

The lag uses angular values including zero but does not integrate
against the singular angular weight. Its argument applies on either
branch. The original angular integral still needs Re s > −1.
-/

@[expose] public section
noncomputable section
open Set CLRT.Volterra
namespace CLRT.ABC

def LagBranch (V : Set ℂ) (s : ℂ → ℂ) (c L : ℝ) :=
  Branch V s c L ∨ (c = 1 ∧ L = 1 ∧ CriticalBranch V s)

namespace LagBranch
variable {V U : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε d v x ξ : ℝ}

theorem opened (h : LagBranch V s c L) : IsOpen V :=
  h.elim Branch.opened (fun ht => ht.2.2.opened)

theorem contains (h : LagBranch V s c L) : scales L ⊆ V := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact h.contains
  · simpa [scales] using h.contains

theorem restrict (h : LagBranch V s c L) (ho : IsOpen U) (hi : scales L ⊆ U)
    (hu : U ⊆ V) : LagBranch U s c L := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact Or.inl (h.restrict ho hi hu)
  · exact Or.inr ⟨rfl,rfl,h.restrict ho (by simpa [scales] using hi) hu⟩

theorem A_continuous (h : LagBranch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => A s w p.1.1 p.1.2 p.2)
      ((V ×ˢ Icc (0:ℝ) d) ×ˢ Icc (0:ℝ) v) := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact Volterra.A_continuous h hw hv he
  · exact CriticalBranch.A_continuous h hw hv he

theorem A_analytic (h : LagBranch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hξ : ξ ∈ Icc (0:ℝ) d)
    (hx : x ∈ Icc (0:ℝ) v) : AnalyticOnNhd ℂ (fun z => A s w z ξ x) V := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact Volterra.A_analytic h hw hv he hξ hx
  · exact CriticalBranch.A_analytic h hw hv he hξ hx

theorem A_real (h : LagBranch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hξ : ξ ∈ Icc (0:ℝ) d) (hx : x ∈ Icc (0:ℝ) v) : (A s w t ξ x).im = 0 := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact Volterra.A_real h hw hv he ht hξ hx
  · exact CriticalBranch.A_real h hw hv he ht hξ hx

theorem A_zero_lower (h : LagBranch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hx : x ∈ Icc (0:ℝ) v) : 1-v ≤ (A s w t 0 x).re := by
  rcases h with h|⟨rfl,rfl,h⟩
  · exact Volterra.A_zero_lower h hw hv he ht hx
  · exact CriticalBranch.A_zero_lower h hw hv he ht hx

end LagBranch
end CLRT.ABC
