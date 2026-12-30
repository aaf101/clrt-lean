module

public import CLRT.Loss
public import CLRT.Completeness
public import CLRT.Classification

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace CLRT
open Conditional (gaussian gaussian_ac)
open FixedT (powerAt)
variable {k : ℕ}

private def nullRule (ψ : Test (Columns k)) : Test (Fin k → ℝ) where
  reject := conditionalRejection ψ
  measurable := ψ.measurable.stronglyMeasurable.integral_prod_left'.measurable
  bounds t := by
    let f : Test (Fin k → ℝ) := ⟨fun s => ψ.reject (s,t),
      ψ.measurable.comp (measurable_id.prodMk measurable_const), fun _ => ψ.bounds _⟩
    exact power_mem (fun _ : Unit => gaussian 0) f ()


/-- `prop:conditional`. Completeness turns unconditional similarity under
all structural nulls into conditional similarity at every null mean of T. -/
theorem condSimilar_of_similar (C : Coordinates) {ψ : Test (Columns k)} {α : ℝ}
    (h : Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ)
    (hα : α ∈ Icc (0 : ℝ) 1) : CondSimilar α ψ := by
  let g : Test (Fin k → ℝ) := ⟨fun _ => α, measurable_const, fun _ => hα⟩
  have he (m : Fin k → ℝ) : (∫ x, (nullRule ψ).reject x ∂gaussian m) =
      ∫ x, g.reject x ∂gaussian m := by
    have hs := h (C.β₀, C.r₂⁻¹ • m) rfl
    simp only [power, structuralLaw, sub_self, mul_zero, zero_smul, add_zero,
      smul_inv_smul₀ C.hr₂] at hs
    have hF : (∫ p, ψ.reject p ∂columnsLaw 0 m) =
        ∫ x, (nullRule ψ).reject x ∂gaussian m := integral_prod_symm _ (ψ.integrable _)
    rw [← hF, hs]
    simp [g]
  intro m
  exact (gaussian_ac m 0).ae_eq (gaussian_complete (nullRule ψ) g he)
private theorem hpKnown (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (q : ℝ) (hq : 0 ≤ q) : 0 < knownCritical n α q := by
  rw [knownCritical, max_eq_left hq]
  exact (Calibration.cutoff_spec (chiCalibration n) hα hq).1

/-- `prop:conditional`, first assertion. The CLRT at the calibrated cutoff
cannot be improved at a fixed value of T. -/
theorem conditional_admissibility (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (t : Fin (n+1) → ℝ) (ψ : Test (Columns (n+1))) :
    let φ := asTest (levelRule hα n) (n+1)
    conditionalRejection ψ t ≤ conditionalRejection φ t →
    (∀ m, m ≠ 0 → powerAt φ t m ≤ powerAt ψ t m) →
    ∀ m, powerAt ψ t m = powerAt φ t m := by
  cases n with
  | zero =>
    exact FixedT.clrt_admissible (c := fun _ => zStar hα ^ 2)
      measurable_const t (sq_pos_of_pos (zStar_spec hα).1) ψ
  | succ n =>
    exact FixedT.clrt_admissible (knownCritical_measurable n hα) t
      (hpKnown n hα _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ψ
/-- `prop:conditional`, second assertion. The same first stage works on a
set of positive probability under the alternative's own marginal law of T.
The proof does not use Lemma 1. -/
theorem conditional_loss (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (C : Coordinates) (ψ : Test (Columns (n+1))) {β η : ℝ}
    (hβ : β ≠ C.β₀) (hη : 0 < η) :
    let φ := asTest (levelRule hα n) (n+1)
    Dominates (structuralLaw C (n+1)) (fun θ => θ.1 = C.β₀) ψ φ →
    ∃ v : Fin (n+1) → ℝ, 0 < strength v ∧ strength v < η ∧
      0 < gaussian ((C.r₂ + C.r₃ * (β - C.β₀)) • v)
        {t | powerAt ψ t ((C.r₁ * (β - C.β₀)) • v) <
          powerAt φ t ((C.r₁ * (β - C.β₀)) • v)} := by
  cases n with
  | zero =>
    intro φ hdom
    exact False.elim (one_admissible hα C ⟨ψ, hdom⟩)
  | succ n =>
    intro φ hdom
    have hφ := known_clrt_condSimilar n hα
    have hs := similar_of_weak_improvement C hφ hdom.1
    have hψ := condSimilar_of_similar C hs ⟨hα.1.le, hα.2.le⟩
    apply loss_given_conditional_size C hβ hη (knownCritical_measurable n hα)
      (hpKnown n hα) ψ hdom
    filter_upwards [hψ 0, hφ 0] with t ht ht'
    exact ht.le.trans ht'.ge

end CLRT
