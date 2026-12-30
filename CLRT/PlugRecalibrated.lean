module

public import CLRT.TheoremFour
public import CLRT.PlugSizeRaw

@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
namespace CLRT.PlugRaw
variable {m n : ℕ} {α γ : ℝ}

/-- `sec:recalibration`. A single index depending only on the level and
dimensions delivers exact size across designs. The binary competitor
has the same size and the same rejection probability at every null. -/
theorem recalibrated_improvement (n : ℕ) (hm : 2 ≤ m) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ γ ∈ Ioo (0:ℝ) α, ∃ hγ : γ ∈ Ioo (0:ℝ) 1,
      (∀ γ' ∈ Ioo (0:ℝ) 1, PlugSize.size (n+1) m γ' = α → γ' = γ) ∧
      ∀ (Z : Matrix (Fin ((n+2)+m)) (Fin (n+2)) ℝ) (hz : Function.Injective Z.mulVec)
        (β₀ : ℝ) (H : Vec ((n+2)+m) ≃ₗᵢ[ℝ] Vec ((n+2)+m)),
      (∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0) →
      let φ := rawRule (n:=n+1) (m:=m) β₀ H hγ
      ∃ ψ : Test (Columns ((n+2)+m)), Comparison Z β₀ ψ φ ∧
        Dominates (law Z) (fun p => p.1 = β₀) ψ φ ∧
        rawSize Z β₀ φ = α ∧ rawSize Z β₀ ψ = α := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨γ,⟨hga,hs⟩,_⟩ := PlugSize.recalibration_unique (n+1) l hα
  have hγ : γ ∈ Ioo (0:ℝ) 1 := ⟨hga.1,hga.2.trans hα.2⟩
  refine ⟨γ,hga,hγ,?_,?_⟩
  · intro γ' hγ' hs'
    exact (PlugSize.size_strictMono (n+1) l).injOn hγ' hγ (hs'.trans hs.symm)
  · intro Z hz β₀ H hH φ
    obtain ⟨ψ,hψ⟩ := improvement Z hz β₀ H hH hm hγ
    have hd := hψ.dominates (by omega)
    have hr := recalibrated_sizes Z hz β₀ H hH hm hγ hs hd.1
    exact ⟨ψ,hψ,hd,hr.1,hr.2.1⟩

end CLRT.PlugRaw
