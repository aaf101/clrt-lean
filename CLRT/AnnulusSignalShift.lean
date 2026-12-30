module

public import CLRT.AnnulusSignalBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz and acceptance bounds for general mean shifts in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

open Conditional (gaussian)
open Rates FirstOrder ProbabilityTheory WithLp
variable {n k N : ℕ} {a b B R α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}
    {u : Fin k → ℝ} {ψ : Test (Columns (n+2))}

open Oracle (X integrable_lr projected_tilt)

private theorem lr_square (hu : colSq u = 1) (m : Fin k → ℝ) (a : ℝ) :
    let L := fun p => exp (a * X u p - a^2/2)
    Integrable (fun p => L p ^ 2) (columnsLaw 0 m) ∧
      (∫ p, L p ^ 2 ∂columnsLaw 0 m) = exp (a^2) := by
  let τ : Test (Columns k) := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have he := projected_tilt u hu m τ (2*a)
  simp [τ] at he
  intro g
  have hh (p : Columns k) : g p ^ 2 = exp (a^2)*exp ((2*a)*X u p-(2*a)^2/2) := by
    unfold g
    rw [sq,←exp_add,←exp_add]
    congr 1
    ring
  simp_rw [hh]
  exact ⟨(integrable_lr u m (2*a)).const_mul _,by rw [integral_const_mul,← he,mul_one]⟩


/-- Gaussian change of law in the final paragraph of `sec:rapid`, for any
pair of rejection probabilities, allowing randomization. -/
theorem disagreement_Cauchy (ψ φ : Test (Columns k)) (hu : colSq u = 1)
    (m : Fin k → ℝ) (a : ℝ) :
    disagreement (columnsLaw (a • u) m) ψ φ ≤
      exp (a^2/2) * √(disagreement (columnsLaw 0 m) ψ φ) := by
  let τ : Test (Columns k) := ⟨fun p => |delta ψ φ p|,
    continuous_abs.measurable.comp (ψ.measurable.sub φ.measurable),
    fun p => ⟨abs_nonneg _,delta_le _ _ _⟩⟩
  let P := columnsLaw 0 m
  let g := fun p => exp (a * X u p - a^2/2)
  have h₁ : Integrable (fun p => τ.reject p ^ 2) P := by
    simp only [sq]
    exact τ.mul_integrable (τ.integrable P)
  obtain ⟨h₂,he⟩ := lr_square hu m a
  have ht : MemLp τ.reject (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq τ.measurable.aestronglyMeasurable]
    exact h₁
  have hg : MemLp g (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq (integrable_lr u m a).aestronglyMeasurable]
    exact h₂
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun p => (τ.bounds p).1) (ae_of_all _ fun p => (exp_pos _).le) ht hg
  have hi : (∫ p, τ.reject p ^ 2 ∂P) ≤ ∫ p, τ.reject p ∂P :=
    integral_mono h₁ (τ.integrable P) fun p =>
      pow_le_of_le_one (τ.bounds p).1 (τ.bounds p).2 (by decide)
  change (∫ p, τ.reject p ∂columnsLaw (a • u) m) ≤ exp (a^2/2) * √(∫ p, τ.reject p ∂P)
  rw [projected_tilt u hu]
  apply hh.trans
  simp only [Real.rpow_two,←sqrt_eq_rpow]
  change √(∫ p, τ.reject p ^ 2 ∂P) * √(∫ p, exp (a*X u p - a^2/2)^2 ∂columnsLaw 0 m) ≤ _
  rw [he,show exp (a^2) = exp (a^2/2)^2 by rw [sq (exp _),←exp_add];congr 1;ring,
    sqrt_sq (exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) (exp_pos _).le


private theorem acceptance (hf : feasible C n hα ψ) (a b : ℝ)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
      2 * (1 - meanPower (knownRule n hα) a b u) := by
  let φ := (clrtLevel n hα).1
  let P := columnsLaw (a • u) (b • u)
  have h : (∫ p, φ.reject p ∂P) ≤ ∫ p, ψ.reject p ∂P :=
    sub_nonneg.mp (feasible_nonneg hf a b u hu)
  have hh : (∫ p, |ψ.reject p - φ.reject p| ∂P) ≤
      ∫ p, (2 - ψ.reject p) - φ.reject p ∂P := by
    exact integral_mono ((ψ.integrable P).sub (φ.integrable P)).abs
      (((integrable_const (2:ℝ)).sub (ψ.integrable P)).sub (φ.integrable P))
      (fun p => abs_le.mpr (by constructor <;> linarith [(ψ.bounds p).2,(φ.bounds p).2]))
  have hi : Integrable (fun p => 2 - ψ.reject p) P := (integrable_const _).sub (ψ.integrable P)
  rw [integral_sub hi (φ.integrable P),
    integral_sub (integrable_const _) (ψ.integrable P),integral_const,probReal_univ,one_smul] at hh
  change (∫ p, |ψ.reject p - φ.reject p| ∂P) ≤ 2 * (1 - ∫ p, φ.reject p ∂P)
  linarith


theorem disagreement_acceptance (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ ψ, feasible C n hα ψ → ∀ a b : ℝ,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤ M * exp (-γ*a^2) := by
  obtain ⟨M,γ,hM,hγ,hh⟩ := miss_bound (n+1) hα
  refine ⟨2*M,γ,by positivity,hγ,fun ψ hf a b u hu => ?_⟩
  rw [mul_assoc]
  exact (acceptance hf a b u hu).trans
    (mul_le_mul_of_nonneg_left (hh a b u hu) zero_le_two)

theorem shifted_rapid (hb : BandRapid C n hα) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ, feasible C n hα ψ → ∀ a b : ℝ,
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 * (1+|b|)^N ≤
        K * exp (a^2/2) := by
  obtain ⟨K,hK,hh⟩ := null_rapid hb N
  refine ⟨√K,by positivity,fun ψ hf a b u hu => ?_⟩
  apply (mul_le_mul_of_nonneg_right (disagreement_Cauchy ψ (clrtLevel n hα).1 hu (b • u) a)
    (by positivity : 0 ≤ (1+|b|)^N)).trans
  rw [mul_assoc,mul_comm _ (exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h := sqrt_le_sqrt (hh ψ hf b u hu)
  rw [sqrt_mul (disagreement_mem _ _ _).1,mul_comm 2 N,pow_mul,sqrt_sq (by positivity)] at h
  exact h

end CLRT.Annulus

