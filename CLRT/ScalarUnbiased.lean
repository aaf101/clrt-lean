module
public import CLRT.Oracle
import Mathlib.Tactic.Linarith

/-! Section 2. The one-instrument CLRT is uniformly most powerful among
unbiased level-α tests, even with arbitrary randomization. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT
open Oracle

def UnbiasedLevel {k : ℕ} (C : Coordinates) (α : ℝ) (ψ : Test (Columns k)) : Prop :=
  Level (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ ∧
  ∀ θ, θ.1 ≠ C.β₀ → α ≤ power (structuralLaw C k) ψ θ

namespace UnbiasedLevel
variable {k : ℕ} {α : ℝ} {C : Coordinates}

private def constant (k : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : Test (Columns k) :=
  ⟨fun _ => α,measurable_const,fun _ => ⟨hα.1.le,hα.2.le⟩⟩

private theorem constant_similar (k : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    CondSimilar α (constant k hα) := by
  intro m
  exact ae_of_all _ fun _ => by simp [conditionalRejection,constant]

private theorem constant_power (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1)
    (θ : ℝ × (Fin k → ℝ)) :
    power (structuralLaw C k) (constant k hα) θ = α := by
  simp [power,structuralLaw,constant]

private theorem constant_valid (C : Coordinates) (k : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    UnbiasedLevel C α (constant k hα) :=
  ⟨fun θ _ => (constant_power C hα θ).le,fun θ _ => (constant_power C hα θ).ge⟩

private theorem comparison {ψ : Test (Columns k)} (h : UnbiasedLevel C α ψ)
    (hα : α ∈ Ioo (0:ℝ) 1) :
    WeaklyImproves (structuralLaw C k) (fun θ => θ.1 = C.β₀) ψ (constant k hα) :=
  (weaklyImproves_iff _ _ _ _).mpr
    ⟨fun θ ht => (h.1 θ ht).trans_eq (constant_power C hα θ).symm,
      fun θ ht => (constant_power C hα θ).trans_le (h.2 θ ht)⟩

/-- The two-sided normal power bound for every unbiased rule. The
direction is known to the rule on the right side of the inequality. -/
theorem direction_bound {n : ℕ} {ψ : Test (Columns (n+1))}
    (h : UnbiasedLevel C α ψ) (hα : α ∈ Ioo (0:ℝ) 1)
    (u : Fin (n+1) → ℝ) (hu : colSq u = 1) (a b : ℝ) :
    (∫ p, ψ.reject p ∂columnsLaw (a • u) (b • u)) ≤
      ∫ p, (oracle u (zStar hα)).reject p ∂columnsLaw (a • u) (b • u) := by
  have hs := constant_similar (n+1) hα
  have hw := h.comparison hα
  have hτ := condSimilar_of_similar C (similar_of_weak_improvement C hs hw) ⟨hα.1.le,hα.2.le⟩
  have hm := moment_zero (X u) (measurable_X u) (integrable_exp u (b • u)) ψ
    (fun r => by
      rw [← projected_tilt _ hu,condSimilar_null hτ]
      have hl := all_shifts C hs hw u r b
      simpa [constant] using hl)
  rw [projected_tilt u hu,projected_tilt u hu]
  refine chord_bound (X u) (integrable_X u (b • u)) a (integrable_lr u _ a)
    ψ (oracle u (zStar hα)) (zStar_spec hα).1 (fun _ => rfl) ?_ ?_
  · exact (condSimilar_null hτ _).trans (oracle_size hα u hu _).symm
  · exact hm.trans (odd_moment _ _ _ (oracle_even _ _)).symm

end UnbiasedLevel

variable {α : ℝ}

private theorem unit_one : colSq (1 : Fin 1 → ℝ) = 1 := by simp [colSq]

/-- For one instrument the two-sided normal rule, Anderson–Rubin rule,
and conditional likelihood ratio rule have the same rejection event. -/
theorem one_direction_rule (hα : α ∈ Ioo (0:ℝ) 1) :
    asTest (levelRule hα 0) 1 = oracle 1 (zStar hα) := by
  have hz := (zStar_spec hα).1
  apply (Test.mk.injEq _ _ _ _ _ _).mpr
  funext p
  have ht : zStar hα ^ 2 < p.1 0 ^ 2 ↔ zStar hα < |p.1 0| := by
    rw [← sq_abs (p.1 0), sq_lt_sq₀ hz.le (abs_nonneg _)]
  change (asTest (levelRule hα 0) 1).reject (p.1,p.2) = _
  rw [levelRule,clrt_reject]
  simp [colSq,colDot,lr_one_instrument,ht]

theorem UnbiasedLevel.one_bound {ψ : Test (Columns 1)} {C : Coordinates}
    (h : UnbiasedLevel C α ψ) (hα : α ∈ Ioo (0:ℝ) 1) (θ : ℝ × (Fin 1 → ℝ)) :
    power (structuralLaw C 1) ψ θ ≤
      power (structuralLaw C 1) (asTest (levelRule hα 0) 1) θ := by
  have he : θ.2 = θ.2 0 • (1 : Fin 1 → ℝ) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  rw [one_direction_rule]
  unfold power structuralLaw
  rw [he,smul_smul,smul_smul]
  exact h.direction_bound hα 1 unit_one _ _

/-- Section 2.3. At k=1 the CLRT is itself unbiased, and at every
alternative it has weakly higher power than any unbiased level-α test. -/
theorem one_umpu (C : Coordinates) (hα : α ∈ Ioo (0:ℝ) 1) :
    let φ := asTest (levelRule hα 0) 1
    UnbiasedLevel C α φ ∧ ∀ ψ : Test (Columns 1), UnbiasedLevel C α ψ →
      ∀ θ, power (structuralLaw C 1) ψ θ ≤ power (structuralLaw C 1) φ θ := by
  refine ⟨⟨?_,?_⟩,fun _ h θ => h.one_bound hα θ⟩
  · rintro ⟨β,w⟩ ht
    change β = C.β₀ at ht
    subst β
    rw [one_direction_rule]
    simp only [power,structuralLaw,sub_self,mul_zero,zero_smul,add_zero]
    exact (oracle_size hα 1 unit_one _).le
  · intro θ _
    exact (UnbiasedLevel.constant_power C hα θ).symm.trans_le
      ((UnbiasedLevel.constant_valid C 1 hα).one_bound hα θ)

end CLRT

