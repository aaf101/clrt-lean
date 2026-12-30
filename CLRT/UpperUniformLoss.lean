module

public import CLRT.UpperStripDefs

/-!
# Uniformity of moments over the comparison class

In `sec:logproof`, unbounded individual integrals would produce a
single feasible geometric mixture with infinite integral. The argument
uses pointwise retention of a fixed component's contribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Upper
open Rates FirstOrder

variable {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}

private theorem weight_positive (j : ℕ) : 0 < weight j := by
  unfold weight
  positivity

/-- `sec:logproof`. Geometric mixing preserves the risk comparison at
every structural parameter. -/
theorem mix_feasible (ψ : ℕ → Test (Columns (n+2))) (h : ∀ j, feasible C n hα (ψ j)) :
    feasible C n hα (mix ψ) := by
  let P := structuralLaw C (n+2)
  let H := fun θ : ℝ × (Fin (n+2) → ℝ) => θ.1 = C.β₀
  let φ := (clrtLevel n hα).1
  have hp (θ) : HasSum (fun j => weight j * power P (ψ j) θ) (power P (mix ψ) θ) := by
    have : IsFiniteMeasure (P θ) := by unfold P structuralLaw; infer_instance
    exact mix_integral (P θ) ψ
  have hc (θ) : HasSum (fun j => weight j * power P φ θ) (power P φ θ) := by
    simpa only [one_mul] using weight_sum.mul_right (power P φ θ)
  have hi (j) := (weaklyImproves_iff P H (ψ j) φ).mp (h j)
  apply (weaklyImproves_iff P H _ _).mpr
  constructor
  · exact fun θ hθ => hasSum_le (fun j => mul_le_mul_of_nonneg_left
      ((hi j).1 θ hθ) (weight_positive j).le) (hp θ) (hc θ)
  · exact fun θ hθ => hasSum_le (fun j => mul_le_mul_of_nonneg_left
      ((hi j).2 θ hθ) (weight_positive j).le) (hc θ) (hp θ)

/-- `sec:logproof`. A finite integral at every feasible rule has a
uniform upper bound if each weighted contribution is retained by the
mixture. The measure may be infinite. -/
theorem uniform_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Test (Columns (n+2)) → Ω → ℝ)
    (hi : ∀ ψ, feasible C n hα ψ → Integrable (F ψ) μ)
    (hm : ∀ ψ : ℕ → Test (Columns (n+2)), (∀ j, feasible C n hα (ψ j)) →
      ∀ j x, weight j * F (ψ j) x ≤ F (mix ψ) x) :
    ∃ B : ℝ, 0 < B ∧ ∀ ψ, feasible C n hα ψ → Integrable (F ψ) μ ∧ (∫ x, F ψ x ∂μ) ≤ B := by
  suffices ∃ B : ℝ, 0 < B ∧ ∀ ψ, feasible C n hα ψ → (∫ x, F ψ x ∂μ) ≤ B by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨B,hB,fun ψ hψ => ⟨hi ψ hψ,h ψ hψ⟩⟩
  by_contra! h
  choose ψ hψ hb using fun j : ℕ =>
    h (((j:ℝ)+1)/weight j) (div_pos (by positivity) (weight_positive j))
  have hf := hi (mix ψ) (mix_feasible ψ hψ)
  obtain ⟨j,hj⟩ := exists_nat_gt (∫ x, F (mix ψ) x ∂μ)
  have hu := integral_mono ((hi (ψ j) (hψ j)).const_mul (weight j)) hf (hm ψ hψ j)
  rw [integral_const_mul] at hu
  exact (not_lt_of_ge hu) ((hj.trans (lt_add_one _)).trans
    ((div_lt_iff₀' (weight_positive j)).mp (hb j)))

theorem positive_component (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : ℕ → Test (Columns (n+2))) (j : ℕ) (p : Columns (n+2)) :
    weight j * positive n hα (ψ j) p ≤ positive n hα (mix ψ) p := by
  have hb : (clrtLevel n hα).1.Binary :=
    fun x => clrt_binary (knownCritical_measurable n hα) (statistic x)
  unfold positive
  rcases hb p with ha|hr
  · rw [ha,sub_zero,sub_zero,max_eq_left ((ψ j).bounds p).1,max_eq_left ((mix ψ).bounds p).1]
    have h := mix_integral (Measure.dirac p) ψ
    simp only [integral_dirac] at h
    exact (h.summable.le_tsum j (fun i _ =>
      mul_nonneg (weight_positive i).le ((ψ i).bounds p).1)).trans_eq h.tsum_eq
  · rw [hr,max_eq_right (sub_nonpos.mpr ((ψ j).bounds p).2),mul_zero]
    exact le_max_right _ _

/-- `sec:logproof`. The indicator of acceptance by the binary CLRT
does not depend on the mixture component, so individual loss moments
imply the uniform loss bound. -/
theorem loss_uniform (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ ψ, feasible C n hα ψ → ∀ l ∈ Ioo (1:ℝ) 2,
      Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    LossBound C n hα := by
  intro l hl
  refine uniform_integrals (columnsLaw 0 0) (fun ψ => loss n hα ψ l)
    (fun ψ hψ => h ψ hψ l hl) ?_
  intro ψ _ j p
  simp only [loss,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (positive_component n hα ψ j p) (abs_nonneg _)) (Real.exp_pos _).le

end CLRT.Upper
