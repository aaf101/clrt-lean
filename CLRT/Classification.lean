module

public import CLRT.DualSequence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CLRT
open Conditional (gaussian)

private def constVec (r : ℝ) : Fin 1 → ℝ := fun _ => r

private theorem constVec_measurable : Measurable constVec := by
  apply Measurable.of_eval
  intro i
  exact measurable_id

private theorem scalar_push (m : Fin 1 → ℝ) :
    (gaussianReal (m 0) 1).map constVec = gaussian m := by
  have he : (gaussian m).map (Function.eval 0) = gaussianReal (m 0) 1 :=
    (measurePreserving_eval (fun i => gaussianReal (m i) 1) 0).map_eq
  have hi : constVec ∘ Function.eval (0 : Fin 1) = (id : (Fin 1 → ℝ) → _) := by
    funext x i
    exact congrArg x (Subsingleton.elim 0 i)
  rw [← he, Measure.map_map constVec_measurable (measurable_pi_apply 0), hi, Measure.map_id]

private def scalarView (φ : Test (Columns 1)) : Test (ℝ × ℝ) :=
  ⟨φ.reject ∘ Prod.map constVec constVec,
    φ.measurable.comp (constVec_measurable.prodMap constVec_measurable), fun _ => φ.bounds _⟩

private theorem scalar_power (C : Coordinates) (ψ : Test (Columns 1)) (β : ℝ) (v : Fin 1 → ℝ) :
    power (structuralLaw C 1) ψ (β, v) =
      power (Scalar.experiment C) (scalarView ψ) (β, v 0) := by
  have hp (s t : Fin 1 → ℝ) :
      (Scalar.law (s 0) (t 0)).map (Prod.map constVec constVec) = columnsLaw s t := by
    unfold Scalar.law columnsLaw
    rw [← Measure.map_prod_map _ _ constVec_measurable constVec_measurable,
      scalar_push, scalar_push]
  unfold power structuralLaw
  rw [← hp, integral_map (constVec_measurable.prodMap constVec_measurable).aemeasurable
    ψ.measurable.aestronglyMeasurable]
  simp only [Scalar.experiment, scalarView, Function.comp_apply, Coordinates.a, Coordinates.b,
    Pi.smul_apply, smul_eq_mul, mul_comm (v 0), mul_assoc]

/-- The unique positive square root of the χ²₁ cutoff in `sec:clrt`. -/
def zStar {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :=
  (Scalar.calibration hα.1 hα.2).exists.choose

theorem zStar_spec {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 < zStar hα ∧ ∀ b, Scalar.power (Scalar.cutoff (zStar hα)) 0 b = α :=
  (Scalar.calibration hα.1 hα.2).exists.choose_spec

/-- The statistic-based CLRT for k = n+1, allowing exactly the positive
integer dimensions from `thm:main`. -/
def levelRule {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : ℕ → Test Data
  | 0 => clrt (fun _ => zStar hα ^ 2) measurable_const
  | n+1 => knownRule n hα

private theorem scalar_decision {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (p : ℝ × ℝ) :
    (scalarView (asTest (levelRule hα 0) 1)).reject p = Scalar.cutoff (zStar hα) p := by
  have hz := (zStar_spec hα).1
  have he : p.1 ^ 2 ≤ zStar hα ^ 2 ↔ |p.1| ≤ zStar hα := by
    rw [← sq_abs p.1, sq_le_sq₀ (abs_nonneg _) hz.le]
  have ht : zStar hα ^ 2 < p.1 ^ 2 ↔ zStar hα < |p.1| := by
    simpa only [not_le] using not_congr he
  simp only [scalarView, Function.comp_apply, Prod.map, levelRule, clrt_reject]
  simp [colSq, colDot, constVec, lr_one_instrument, Scalar.cutoff, ht]

/-- `thm:main`, k=1, with the same structural-law definition as in higher
dimensions. The proof uses no dual hypothesis. -/
theorem one_admissible {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (C : Coordinates) :
    Admissible (structuralLaw C 1) (fun θ => θ.1 = C.β₀) (asTest (levelRule hα 0) 1) := by
  let φ := asTest (levelRule hα 0) 1
  have he (τ : Test (Columns 1)) (β : ℝ) (v : Fin 1 → ℝ) :
      risk (structuralLaw C 1) (fun θ => θ.1 = C.β₀) τ (β, v) =
      risk (Scalar.experiment C) (fun θ => θ.1 = C.β₀) (scalarView τ) (β, v 0) := by
    simp only [risk, scalar_power]
  have heq : scalarView φ = Scalar.rule (zStar hα) := by
    have h : (scalarView φ).reject = (Scalar.rule (zStar hα)).reject :=
      funext (scalar_decision hα)
    exact (Test.mk.injEq _ _ _ _ _ _).mpr h
  have hsc := Scalar.admissible_structural C (zStar hα) (zStar_spec hα).1.le
  rw [← heq] at hsc
  rintro ⟨ψ, hw, ⟨β,v⟩, hlt⟩
  apply hsc
  refine ⟨scalarView ψ, ?_, (β, v 0), ?_⟩
  · rintro ⟨b,w⟩
    have h := hw (b, constVec w)
    rw [he, he] at h
    exact h
  · rw [he, he] at hlt
    exact hlt

/-- `thm:main`. The known-covariance classification conditional solely
on Lemma 1. k = n+1 and the first-stage vector is in whitened coordinates. -/
theorem classification_given_lemma_one (h : LemmaOne) (n : ℕ)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (C : Coordinates) :
    (¬ Admissible (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀)
      (asTest (levelRule hα n) (n+1))) ↔ 2 ≤ n+1 := by
  cases n with
  | zero =>
    exact iff_of_false (not_not_intro (one_admissible hα C)) (by decide)
  | succ n =>
    obtain ⟨ψ, _, _, hd⟩ := known_given_lemma_one h n hα 0 le_rfl
    exact iff_of_true (fun ha => ha ⟨asTest ψ _, hd C⟩) (by omega)

end CLRT
