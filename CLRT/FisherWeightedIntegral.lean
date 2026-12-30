module

public import CLRT.FisherWeightedLaw
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

open Conditional (gaussian)
open Rates
namespace Window
variable {f L : (Fin k → ℝ) → ℝ} {B : ℝ}

theorem joint_unit (j : Fin k) (b : ℝ) : ∀ᵐ p ∂joint k b, colSq p.1 = 1 := by
  rw [joint,ae_map_iff (move_meas k b).aemeasurable
    (measurableSet_eq_fun (by unfold colSq;fun_prop) measurable_const)]
  exact Measure.quasiMeasurePreserving_fst.ae (directions_unit j)

theorem joint_similar {ψ φ : Test (Columns k)} (hψ : CondSimilar α ψ)
    (hφ : CondSimilar α φ) (b : ℝ) :
    ∀ᵐ p ∂joint k b, conditionalRejection ψ p.2 = conditionalRejection φ p.2 := by
  have hm (τ : Test (Columns k)) : Measurable (conditionalRejection τ) :=
    τ.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have he : MeasurableSet {p : Columns k | conditionalRejection ψ p.2 =
      conditionalRejection φ p.2} := measurableSet_eq_fun ((hm ψ).comp measurable_snd)
        ((hm φ).comp measurable_snd)
  rw [joint,ae_map_iff (move_meas k b).aemeasurable he]
  apply (Measure.ae_prod_iff_ae_ae ((move_meas k b) he)).mpr
  exact ae_of_all _ fun u => similar_ae hψ hφ (b • u)

theorem sGain_meas (ψ φ : Test (Columns k)) (a : ℝ) :
    Measurable (fun p : Columns k => sGain ψ φ p.1 a p.2) := by
  have hm : Measurable (fun p : Columns k × (Fin k → ℝ) =>
      change ψ φ p.1.2 (a • p.1.1 + p.2)) := by
    have h₁ := ψ.measurable
    have h₂ := φ.measurable
    unfold change
    fun_prop
  convert (hm.stronglyMeasurable.integral_prod_right' (ν := gaussian 0)).measurable using 1
  funext p
  rw [sGain,← shifted_gaussian (a • p.1),integral_map_of_stronglyMeasurable
    (by fun_prop : Measurable (fun x => a • p.1 + x)) (change_meas _ _ _).stronglyMeasurable]

theorem pair_abs (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a : ℝ) (T : Fin k → ℝ) :
    |pair ψ φ u a T| ≤ 2 := by
  have h (a : ℝ) : |sGain ψ φ u a T| ≤ 1 := by
    rw [sGain,← norm_eq_abs]
    have hi := norm_integral_le_of_norm_le (μ := gaussian (a • u))
      (f := change ψ φ T) (integrable_const (1:ℝ)) (ae_of_all _ fun S =>
        (norm_eq_abs _).trans_le (change_abs ψ φ T S))
    simpa using hi
  exact (abs_add_le _ _).trans (by linarith [h a,h (-a)])

def wGain (ψ φ : Test (Columns k)) (a : ℝ) (f : (Fin k → ℝ) → ℝ) (p : Columns k) :=
  f p.1 ^ 2 * pair ψ φ p.1 a p.2

theorem wGain_integrable (j : Fin k) (ψ φ : Test (Columns k)) (a b : ℝ)
    (hf : Measurable f) (hb : ∀ u, colSq u = 1 → f u ∈ Icc 0 B) :
    Integrable (wGain ψ φ a f) (joint k b) := by
  have hm : Measurable (wGain ψ φ a f) :=
    ((hf.comp measurable_fst).pow_const 2).mul ((sGain_meas ψ φ a).add (sGain_meas ψ φ (-a)))
  refine Integrable.of_bound hm.aestronglyMeasurable (B^2*2) ?_
  filter_upwards [joint_unit j b] with p hp
  rw [norm_eq_abs,wGain,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := hb p.1 hp
  exact mul_le_mul (pow_le_pow_left₀ h.1 h.2 _) (pair_abs _ _ _ _ _) (abs_nonneg _) (sq_nonneg _)

def wNorm (b : ℝ) (f L : (Fin k → ℝ) → ℝ) (p : Columns k) :=
  exp (colSq (p.2-b • p.1)/4) * (f p.1 ^ 2 + L p.1 ^ 2)

theorem weight_int (j : Fin k) (hf : Measurable f) (hb : ∀ u, colSq u = 1 → f u ∈ Icc 0 B) :
    Integrable (fun u => f u ^ 2) (directions k) := by
  refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B^2) ?_
  filter_upwards [directions_unit j] with u hu
  rw [norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hb _ hu).1 (hb _ hu).2 _

def noiseMoment (k : ℕ) := ∫ t : Fin k → ℝ, exp (colSq t / 4) ∂gaussian 0

theorem norm_integral (j : Fin k) (b : ℝ)
    (hf : Measurable f) (hL : Measurable L)
    (hb : ∀ u, colSq u = 1 → f u ∈ Icc 0 B ∧ L u ∈ Icc 0 B) :
    Integrable (wNorm b f L) (joint k b) ∧
      (∫ p, wNorm b f L p ∂joint k b) = noiseMoment k *
        ((∫ u, f u ^ 2 ∂directions k) + (∫ u, L u ^ 2 ∂directions k)) := by
  have hm : Measurable (wNorm b f L) := by unfold wNorm colSq; fun_prop
  have hi := weight_int j hf (fun u hu => (hb u hu).1)
  have hi' := weight_int j hL (fun u hu => (hb u hu).2)
  have he (p : Columns k) : wNorm b f L (move b p) =
      (f p.1 ^ 2 + L p.1 ^ 2) * exp (colSq p.2 / 4) := by
    simp [wNorm,move,mul_comm]
  rw [joint,integrable_map_measure hm.aestronglyMeasurable (move_meas k b).aemeasurable,
    integral_map_of_stronglyMeasurable (move_meas k b) hm.stronglyMeasurable]
  simp only [Function.comp_def,he]
  have hi'' := (hi.add hi').mul_prod (noise_exp k)
  refine ⟨hi'',?_⟩
  rw [integral_prod_mul (f := fun u => f u ^ 2 + L u ^ 2)
    (g := fun t : Fin k → ℝ => exp (colSq t / 4)),integral_add hi hi',mul_comm]
  rfl

theorem flip_same (b : ℝ) {g : Columns k → ℝ} (hi : Integrable g (joint k b)) :
    Integrable (fun p => g (flipLine p)) (joint k b) ∧
      (∫ p, g (flipLine p) ∂joint k b) = ∫ p, g p ∂joint k b := by
  have hm := flip_preserving k b
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have he := hi.aestronglyMeasurable
  rw [← hm.map_eq] at he
  exact (integral_map hm.measurable.aemeasurable he).symm.trans
    (by rw [hm.map_eq])

theorem angular_int (ψ φ : Test (Columns k)) (a b : ℝ)
    (hi' : Integrable (fun u => f u ^ 2) (directions k)) :
    Integrable (fun u => f u ^ 2 * gain (columnsLaw (a • u) (b • u)) ψ φ) (directions k) := by
  have hg : Continuous (fun u : Fin k → ℝ =>
      gain (columnsLaw (a • u) (b • u)) ψ φ) := by
    simpa only [gain,Pi.sub_apply,Function.comp_def] using
      ((continuous_power ψ).sub (continuous_power φ)).comp
        (by fun_prop : Continuous (fun u : Fin k → ℝ => (a • u,b • u)))
  exact hi'.mul_bdd (c := 1) hg.measurable.aestronglyMeasurable
    (ae_of_all _ fun u => (norm_eq_abs _).trans_le (abs_le.mpr (gain_mem (columnsLaw (a • u) (b • u)) ψ φ)))

theorem wGain_le (j : Fin (n+2)) {C : Coordinates}
    {ψ : Test (Columns (n+2))} {hα : α ∈ Ioo (0:ℝ) 1} (hψ : feasible C n hα ψ)
    (a b : ℝ) (f : (Fin (n+2) → ℝ) → ℝ)
    (hi' : Integrable (fun u => f u ^ 2) (directions (n+2)))
    (hi : Integrable (wGain ψ (clrtLevel n hα).1 a f) (joint (n+2) b)) :
    (∫ u, f u ^ 2 * gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1
        ∂directions (n+2)) ≤
      ∫ p, wGain ψ (clrtLevel n hα).1 a f p ∂joint (n+2) b := by
  let φ := (clrtLevel n hα).1
  let g := wGain ψ φ a f
  have hm : Integrable (fun p => g (move b p))
      ((directions (n+2)).prod (gaussian 0)) :=
    hi.comp_measurable (move_meas _ _)
  have h : Integrable (fun u => f u ^ 2 *
        (gain (columnsLaw (a • u) (b • u)) ψ φ + gain (columnsLaw (-a • u) (b • u)) ψ φ))
      (directions (n+2)) := by
    refine hm.integral_prod_left.congr (ae_of_all _ fun u => ?_)
    simp only [g,wGain,move,integral_const_mul,(pair_shift ψ φ u a b).2]
  rw [joint,integral_map (move_meas _ _).aemeasurable hi.aestronglyMeasurable,
    integral_prod _ hm]
  simp only [g,wGain,move,integral_const_mul]
  have he (u : Fin (n+2) → ℝ) := (pair_shift ψ φ u a b).2.symm
  simp_rw [he]
  have ha := angular_int ψ φ a b hi'
  exact integral_mono_ae ha h ((directions_unit j).mono fun u hu =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (feasible_nonneg hψ _ _ u hu))
      (sq_nonneg _))

end Window

end CLRT.Fisher

