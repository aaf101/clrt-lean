module

public import CLRT.RawDecision
public import CLRT.RawSplit
public import CLRT.Classification

/-!
# Decision problem on the original observations

The observed columns contain the structural Gaussian pair and an
independent residual pair in invertible coordinates. The linear map θ
reparameterizes the first stage but leaves β, the null, and the distinction
between zero and nonzero first stages unchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CLRT.Raw

variable {k l : ℕ}

instance (C : Coordinates) (p : ℝ × (Fin k → ℝ)) :
    IsProbabilityMeasure (structuralLaw C k p) := by
  unfold structuralLaw
  infer_instance

/-- `eq:experiment`. A bijection on the first stage precisely transports
the raw data experiment, including all its randomized competitors. -/
theorem reduction (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (θ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
    (hH : ∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0) :
    Reduction (rawLaw C Z) (structuralLaw C k) (columnsLaw (k := l) 0 0)
      (fun p => (p.1,θ p.2)) (observe C H) := by
  refine ⟨?_,rawLaw_observe C Z θ H hH⟩
  rintro ⟨β,v⟩
  exact ⟨(β,θ.symm v),Prod.ext rfl (θ.apply_symm_apply v)⟩

/-- `thm:main`. Equivalence of admissibility in the experiment on Y and
the one on the retained Gaussian columns, for any reduced rule. -/
theorem admissible_iff (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (θ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
    (hH : ∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0)
    (φ : Test (Columns k)) :
    Admissible (rawLaw C Z) (fun p => p.1 = C.β₀) (lift (observe C H) φ) ↔
      Admissible (structuralLaw C k) (fun p => p.1 = C.β₀) φ :=
  (reduction C Z θ H hH).admissible_iff (fun p => p.1 = C.β₀) φ

/-- `thm:main`. Classification on the full observations, including
competitors that use the residuals and arbitrary measurable randomization. -/
theorem classification (h : LemmaOne) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) (Z : Matrix (Fin ((n+1)+l)) (Fin (n+1)) ℝ)
    (θ : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ))
    (H : Vec ((n+1)+l) ≃ₗᵢ[ℝ] Vec ((n+1)+l))
    (hH : ∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0) :
    (¬ Admissible (rawLaw C Z) (fun p => p.1 = C.β₀)
      (lift (observe C H) (asTest (levelRule hα n) (n+1)))) ↔ 2 ≤ n+1 := by
  rw [admissible_iff C Z θ H hH]
  exact classification_given_lemma_one h n hα C


section Transfer

open Conditional (gaussian)

variable (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
  (θ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l))
  (hH : ∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0)
  {α ξ δ : ℝ} {φ ψ : Test Data}

include hH

/-- `eq:gain`. The gain floor holds at every identified structural
alternative in the original sampling law, with the same constant. -/
theorem gain (h : Improvement k α ξ φ ψ δ)
    {β : ℝ} {π : Fin k → ℝ} (hβ : β ≠ C.β₀) (hπ : π ≠ 0) :
    gainFloor δ (C.a β (strength (θ π))) (C.b β (strength (θ π))) ≤
      power (rawLaw C Z) (lift (observe C H) (asTest ψ k)) (β,π) -
      power (rawLaw C Z) (lift (observe C H) (asTest φ k)) (β,π) := by
  have ht : θ π ≠ 0 := by simpa using hπ
  have ha := (C.identified_iff β (strength (θ π))).mpr ⟨mt (strength_zero_iff _).mp ht,hβ⟩
  have hr := reduction C Z θ H hH
  rw [hr.power_lift,hr.power_lift,structural_power _ _ _ ht,structural_power _ _ _ ht]
  exact h.gain _ _ _ (direction_unit ht) ha

/-- `eq:size`. Conditional size in the raw experiment, expressed by the
integral identity on every measurable event in T. -/
theorem conditional_size {τ : Test (Columns k)} (hs : CondSimilar α τ)
    (π : Fin k → ℝ) (D : Set (Fin k → ℝ)) (hD : MeasurableSet D) :
    let E := (fun Y => (observe C H Y).1.2) ⁻¹' D
    (∫ Y in E, (lift (observe C H) τ).reject Y ∂rawLaw C Z (C.β₀,π)) =
      (rawLaw C Z (C.β₀,π)).real E * α := by
  intro E
  let e := observe C H
  let ν := columnsLaw (k := l) 0 0
  let m := C.r₂ • θ π
  let S := (Prod.snd : Columns k → _) ⁻¹' D
  have hS : MeasurableSet S := measurable_snd hD
  have hE : MeasurableSet E := (measurable_snd.comp (measurable_fst.comp e.measurable)) hD
  have he := reduction C Z θ H hH
  have h₁ : structuralLaw C k (C.β₀,θ π) = columnsLaw 0 m := by
    simp [structuralLaw,m]
  have hi := he.rejection_on (lift e τ) (C.β₀,π) S hS
  have hr : (average e ν (lift e τ)).reject = τ.reject := by
    funext x
    simp [average,Test.average,transform,lift]
  have hq : MeasurePreserving e (rawLaw C Z (C.β₀,π)) ((columnsLaw 0 m).prod ν) :=
    ⟨e.measurable,(he.law _).trans (congrArg (fun ρ => ρ.prod ν) h₁)⟩
  rw [h₁,hr] at hi
  rw [← integral_indicator hE]
  refine hi.trans ?_
  rw [columnsLaw, integral_prod_symm _ ((τ.integrable _).indicator hS)]
  have hj : (rawLaw C Z (C.β₀,π)).real E = (gaussian m).real D := by
    exact (measurePreserving_snd.comp (measurePreserving_fst.comp hq)).measureReal_preimage
      hD.nullMeasurableSet
  rw [hj,← smul_eq_mul,← setIntegral_const,← integral_indicator hD]
  refine integral_congr_ae ?_
  filter_upwards [hs m] with t ht
  by_cases hd : t ∈ D
  · simpa [S,Set.indicator,hd,conditionalRejection] using ht
  · simp [S,Set.indicator,hd]

end Transfer

/-- `thm:main`, `eq:size` and `eq:gain` on the raw observations. -/
structure Witness (C : Coordinates) (Z : Matrix (Fin (k+l)) (Fin k) ℝ)
    (θ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (H : Vec (k+l) ≃ₗᵢ[ℝ] Vec (k+l)) (α ξ δ : ℝ) (φ ψ : Test (Columns (k+l))) : Prop where
  positive : 0 < δ
  binary : ψ.Binary
  dominates : Dominates (rawLaw C Z) (fun p => p.1 = C.β₀) ψ φ
  agree : ∀ Y, let p := (observe C H Y).1
               gramMinus (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ ξ →
                 ψ.reject Y = φ.reject Y
  size : ∀ π (D : Set (Fin k → ℝ)), MeasurableSet D →
    let E := (fun Y => (observe C H Y).1.2) ⁻¹' D
    (∫ Y in E, ψ.reject Y ∂rawLaw C Z (C.β₀,π)) = (rawLaw C Z (C.β₀,π)).real E * α
  gain : ∀ β π, β ≠ C.β₀ → π ≠ 0 →
    gainFloor δ (C.a β (strength (θ π))) (C.b β (strength (θ π))) ≤
      power (rawLaw C Z) ψ (β,π) - power (rawLaw C Z) φ (β,π)

/-- `thm:main`. A single pair (ψ, δ) works for all raw designs and
coordinate choices. Only the measurable observation map changes. -/
theorem common_improvement (h : LemmaOne) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ {l : ℕ} (C : Coordinates) (Z : Matrix (Fin ((n+2)+l)) (Fin (n+2)) ℝ)
        (θ : (Fin (n+2) → ℝ) ≃ₗ[ℝ] (Fin (n+2) → ℝ))
        (H : Vec ((n+2)+l) ≃ₗᵢ[ℝ] Vec ((n+2)+l)),
        (∀ π, rotate H (Z.mulVec π) = Fin.append (θ π) 0) →
        Witness C Z θ H α ξ δ (lift (observe C H) (asTest (knownRule n hα) (n+2)))
          (lift (observe C H) (asTest ψ (n+2))) := by
  obtain ⟨ψ,δ,hi,hd⟩ := known_given_lemma_one h n hα ξ hξ
  refine ⟨ψ,δ,hi,?_⟩
  intro l C Z θ H hH
  refine ⟨hi.positive,lift_binary _ (fun _ => hi.binary _),
    (reduction C Z θ H hH).dominates (hd C),?_,conditional_size C Z θ H hH hi.size,
    fun _ _ hβ hπ => gain C Z θ H hH hi hβ hπ⟩
  intro Y p hY
  exact hi.agree p.1 p.2 hY

end CLRT.Raw
