module

public import CLRT.FisherEvents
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

open Conditional (gaussian)
open Rates

theorem gain_slice (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a b : ℝ) :
    Integrable (sGain ψ φ u a) (gaussian (b • u)) ∧
    gain (columnsLaw (a • u) (b • u)) ψ φ =
      ∫ T, sGain ψ φ u a T ∂gaussian (b • u) := by
  let P := columnsLaw (a • u) (b • u)
  have hi := ψ.integrable P
  have hj := φ.integrable P
  have hh : Integrable (fun p : Columns k => ψ.reject p - φ.reject p) P := hi.sub hj
  exact ⟨hh.integral_prod_right,by rw [gain,← integral_sub hi hj];exact integral_prod_symm _ hh⟩

theorem pair_shift (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a b : ℝ) :
    Integrable (fun t => pair ψ φ u a (b • u + t)) (gaussian 0) ∧
      gain (columnsLaw (a • u) (b • u)) ψ φ + gain (columnsLaw ((-a) • u) (b • u)) ψ φ =
        ∫ t, pair ψ φ u a (b • u + t) ∂gaussian 0 := by
  have hm : Measurable (fun t => b • u + t) := measurable_const.add measurable_id
  obtain ⟨hi,he⟩ := gain_slice ψ φ u a b
  obtain ⟨hi',he'⟩ := gain_slice ψ φ u (-a) b
  have hh : Integrable (pair ψ φ u a) (gaussian (b • u)) := hi.add hi'
  constructor
  · rw [← shifted_gaussian (b • u)] at hh
    exact hh.comp_measurable hm
  · rw [he,he',← integral_add hi hi']
    change (∫ T, pair ψ φ u a T ∂gaussian (b • u)) = _
    rw [← shifted_gaussian (b • u)] at hh ⊢
    exact integral_map hm.aemeasurable hh.aestronglyMeasurable

theorem similar_ae {ψ φ : Test (Columns k)} (hψ : CondSimilar α ψ)
    (hφ : CondSimilar α φ) (m : Fin k → ℝ) :
    ∀ᵐ t ∂gaussian 0, conditionalRejection ψ (m+t) = conditionalRejection φ (m+t) := by
  have he : ∀ᵐ T ∂gaussian m, conditionalRejection ψ T = conditionalRejection φ T :=
    ((hψ m).and (hφ m)).mono fun _ h => h.1.trans h.2.symm
  rw [← shifted_gaussian m] at he
  exact ae_of_ae_map (by fun_prop : Measurable (fun x => m+x)).aemeasurable he

theorem noise_exp (k : ℕ) :
    Integrable (fun t : Fin k → ℝ => exp (colSq t/4)) (gaussian 0) :=
  (chi_exp_integrable k).comp_measurable (by unfold colSq; fun_prop : Measurable
    (colSq (ι := Fin k)))

/-- `eq:fisher` at constant weights, hence the directionwise upper estimate
of `thm:rates` (ii) for every rotation-invariant rule and every level. -/
theorem invariant_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : High.Fisher n hα := by
  obtain ⟨K,hK,hb⟩ := conditional_rate n hα
  let M := ∫ t : Fin (n+2) → ℝ, exp (colSq t/4) ∂gaussian 0
  refine ⟨K*(|M|+1),exponent,by positivity,exponent_pos,?_⟩
  intro C ψ hf hinv a b u hu hab hn
  let φ := (clrtLevel n hα).1
  by_cases ha : a = 0
  · rw [ha,zero_smul,feasible_null hf,mul_zero]
    positivity
  obtain ⟨hi,he⟩ := pair_shift ψ φ u a b
  have hs := similar_ae (feasible_similar hf) (known_clrt_condSimilar n hα) (b • u)
  have hh := integral_mono_ae (hi.const_mul (b^4))
    ((noise_exp (n+2)).const_mul (K*exp (-exponent*a^2)))
    (hs.mono (fun t ht => hb ψ hinv a b ha hn hab u t hu ht))
  rw [integral_const_mul,integral_const_mul,← he] at hh
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (feasible_nonneg hf (-a) b u hu))
    (by positivity : 0 ≤ b^4)).trans (hh.trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hK.le)
    (exp_pos _).le

end CLRT.Fisher

