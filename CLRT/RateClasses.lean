module

public import CLRT.OracleConsequences
public import CLRT.RateThreshold
public import CLRT.Rates

/-!
# Power and disagreement over the full comparison classes

The structural law fixes the null hypothesis. The pointwise criteria
range over the full sphere, including the line obtained by continuity.
Rotation invariance imposes no separate sign restrictions.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.Rates
open FirstOrder

variable {α : ℝ} {n k : ℕ}

/-- The class D_α in `sec:rates`. By exact null size its risk constraint
means level α and weakly greater power at all alternatives. -/
def feasible (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) :=
  WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ (clrtLevel n hα).1

def invariant (ψ : Test (Columns k)) : Prop :=
  ∀ H : Vec k ≃ₗᵢ[ℝ] Vec k, ∀ S T, ψ.reject (rotate H S,rotate H T) = ψ.reject (S,T)

theorem invariant_data (ψ : Test Data) : invariant (asTest ψ k) :=
  fun H S T => simultaneous_rotation ψ S T _ (rotate_dot H)

theorem feasible_iff (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) :
    let P := structuralLaw C (n+2)
    feasible C n hα ψ ↔ Level P (fun θ => θ.1 = C.β₀) α ψ ∧
      ∀ β π, β ≠ C.β₀ → power P (clrtLevel n hα).1 (β,π) ≤ power P ψ (β,π) := by
  intro P
  have h0 (π) : power P (clrtLevel n hα).1 (C.β₀,π) = α := by
    simpa [P,power,structuralLaw,clrtLevel,knownRule] using
      condSimilar_null (known_clrt_condSimilar n hα) (C.r₂ • π)
  rw [feasible,weaklyImproves_iff]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨?_,fun β π hβ => h (β,π) hβ⟩
    rintro ⟨β,π⟩ (rfl : β = C.β₀)
    exact (hs _ rfl).trans_eq (h0 π)
  · rintro ⟨hs,h⟩
    refine ⟨?_, fun θ hθ => h _ _ hθ⟩
    rintro ⟨β,π⟩ (rfl : β = C.β₀)
    exact (hs _ rfl).trans_eq (h0 π).symm


theorem feasible_similar {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (h : feasible C n hα ψ) : CondSimilar α ψ :=
  condSimilar_of_similar C (similar_of_weak_improvement C (known_clrt_condSimilar n hα) h)
    ⟨hα.1.le,hα.2.le⟩

theorem feasible_nonneg {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (h : feasible C n hα ψ) (a b : ℝ) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) :
    0 ≤ gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 :=
  sub_nonneg.mpr (Oracle.known_direction n hα C ψ u hu a b h).1

theorem feasible_null {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (h : feasible C n hα ψ) (m : Fin (n+2) → ℝ) :
    gain (columnsLaw 0 m) ψ (clrtLevel n hα).1 = 0 :=
  sub_eq_zero.mpr ((condSimilar_null (feasible_similar h) m).trans
    (condSimilar_null (known_clrt_condSimilar n hα) m).symm)

/-- The objective values at radius R for a class of tests, prior to
taking the suprema in `sec:rates`. -/
def values (P : Test (Columns k) → Prop) (φ : Test (Columns k))
    (objective : Measure (Columns k) → Test (Columns k) → Test (Columns k) → ℝ)
    (R : ℝ) : Set ℝ :=
  {x | ∃ ψ, P ψ ∧ ∃ a b : ℝ, a^2+b^2 = R^2 ∧ ∃ u : Fin k → ℝ, colSq u = 1 ∧
    x = objective (columnsLaw (a • u) (b • u)) ψ φ}

def G (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :=
  sSup (values (feasible C n hα) (clrtLevel n hα).1 gain R)

def I (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :=
  sSup (values (fun ψ => feasible C n hα ψ ∧ invariant ψ) (clrtLevel n hα).1 gain R)

def D (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (R : ℝ) :=
  sSup (values (feasible C n hα) (clrtLevel n hα).1 disagreement R)

def A (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (w : ℝ → ℝ) (R : ℝ) :=
  sSup {x | ∃ ψ, feasible C n hα ψ ∧
    x = fixedWAP C w ψ R - fixedWAP C w (clrtLevel n hα).1 R}


theorem gain_mem (μ : Measure (Columns k)) [IsProbabilityMeasure μ] (ψ φ : Test (Columns k)) :
    gain μ ψ φ ∈ Icc (-1:ℝ) 1 := by
  have h₁ : (∫ y, ψ.reject y ∂μ) ∈ Icc (0:ℝ) 1 := power_mem (fun _ : Unit => μ) ψ ()
  have h₂ : (∫ y, φ.reject y ∂μ) ∈ Icc (0:ℝ) 1 := power_mem (fun _ : Unit => μ) φ ()
  unfold gain
  exact ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩

theorem disagreement_mem (μ : Measure (Columns k)) [IsProbabilityMeasure μ]
    (ψ φ : Test (Columns k)) :
    disagreement μ ψ φ ∈ Icc (0:ℝ) 1 := by
  have h (y) : |ψ.reject y - φ.reject y| ≤ 1 := by
    have h₁ := ψ.bounds y
    have h₂ := φ.bounds y
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
  have ht := integral_mono ((ψ.integrable μ).sub (φ.integrable μ)).abs
    (integrable_const (1:ℝ)) h
  rw [integral_const,probReal_univ,one_smul] at ht
  exact ⟨integral_nonneg fun _ => abs_nonneg _,ht⟩

theorem values_bdd (P : Test (Columns k) → Prop) (φ : Test (Columns k))
    (obj : Measure (Columns k) → Test (Columns k) → Test (Columns k) → ℝ) (R : ℝ)
    (hb : ∀ μ : Measure (Columns k), IsProbabilityMeasure μ →
      ∀ ψ, obj μ ψ φ ≤ 1) : BddAbove (values P φ obj R) := by
  refine ⟨1,?_⟩
  rintro x ⟨ψ,_,a,b,_,u,_,rfl⟩
  exact hb _ inferInstance ψ

theorem values_nonempty (j : Fin k) (P : Test (Columns k) → Prop) (φ : Test (Columns k))
    (obj : Measure (Columns k) → Test (Columns k) → Test (Columns k) → ℝ) (R : ℝ)
    (h : P φ) : (values P φ obj R).Nonempty := by
  obtain ⟨u,hu⟩ := (directions_unit j).exists
  exact ⟨_,φ,h,0,R,by simp,u,hu,rfl⟩

theorem feasible_self (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    feasible C n hα (clrtLevel n hα).1 := fun _ => le_rfl

end CLRT.Rates
