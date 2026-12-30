module
public import CLRT.AngularRateShellPolar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The angular shell measured in Q coordinates in Appendix J. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real WithLp
namespace CLRT.AngularMixture
open Annulus.Tail FirstOrder
open Rates
variable {k n : ℕ} {α : ℝ} {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}

/-- Uniformity in the original angular coordinates of J.6. -/
theorem AngularIntegrable.uniform (h : AngularIntegrable C n hα) : AngularMoment C n hα := by
  intro v hv c hc
  let F := fun ψ => angularDensity ψ (clrtLevel n hα).1 c
  have hm (ψ : ℕ → Test (Columns (n+2))) (hf : ∀ j, feasible C n hα (ψ j)) (j : ℕ)
      (p : (Fin (n+2) → ℝ) × ℝ) :
      Rates.weight j * F (ψ j) p ≤ F (Rates.mix ψ) p := by
    have hw (a b : ℝ) := component_le_gain (columnsLaw (a • p.1) (b • p.1))
      ψ (clrtLevel n hα).1 (fun i => sub_nonneg.mpr (Oracle.all_shifts C
        (known_clrt_condSimilar n hα) (hf i) p.1 a b)) j
    unfold F angularDensity signedGain
    rw [← mul_assoc,mul_div_assoc',mul_add]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (hw _ _) (hw _ _)) two_pos.le) (exp_pos _).le
  obtain ⟨B,hB,hf⟩ := Upper.uniform_integrals (angularMeasure _ v) F (h v hv c hc) hm
  refine ⟨B,hB,?_⟩
  intro ψ hψ
  obtain ⟨hi,hl⟩ := hf ψ hψ
  rw [angularMeasure,integral_prod _ hi] at hl
  exact ⟨hi,hl⟩


private theorem jacobian {u : Fin (n+2) → ℝ} (hu : colSq u = 1) {y : ℝ} (hy : 0<y) :
    Q (√(2*y) • u) = y := by
  rw [Q,colSq_smul,hu,sq_sqrt (by positivity)]
  ring

theorem shell_spatial_pos (n : ℕ) : 0 < spatialFactor n := by
  apply mul_pos (by positivity)
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- A uniform bound on the weighted mass controls each shell, with no polynomial loss. -/
theorem shell_of_weight {κ z : ℝ} (hκ : 0 ≤ κ) (hz : 1 ≤ z)
    (F : Test (Fin (n+2) → ℝ)) (g : (Fin (n+2) → ℝ) → ℝ)
    (hg : Integrable g) (he : ∀ V, F.reject V * exp (κ * Q V) ≤ g V) :
    spatialFactor n * (∫ y in Icc z (z+1), ∫ u, F.reject (√(2*y) • u) ∂directions (n+2))
      ≤ (∫ V, g V) * exp (-κ*z) := by
  let I := Icc z (z+1)
  let G := fun V : Fin (n+2) → ℝ => F.reject V * I.indicator
    (fun y => 1 / (√(2*y))^n) (Q V)
  have hG (V) : G V ∈ Icc 0 (F.reject V) := by
    by_cases h : Q V ∈ I
    · have hz' : 1 ≤ √(2*Q V) := Real.one_le_sqrt.mpr (by linarith [h.1])
      unfold G
      rw [indicator_of_mem h]
      exact ⟨mul_nonneg (F.bounds V).1 (by positivity),mul_le_of_le_one_right
        (F.bounds V).1 (div_le_one_of_le₀ (one_le_pow₀ hz') (by positivity))⟩
    unfold G
    rw [indicator_of_notMem h,mul_zero]
    exact ⟨le_rfl,(F.bounds V).1⟩
  let htest : Test (Fin (n+2) → ℝ) := ⟨G,F.measurable.mul
    ((Measurable.indicator (by fun_prop) measurableSet_Icc).comp (by unfold Q colSq; fun_prop)),
    fun V => ⟨(hG V).1,(hG V).2.trans (F.bounds V).2⟩⟩
  have hb (V) : G V ≤ g V * exp (-κ*z) := by
    by_cases h : Q V ∈ I
    · apply (hG V).2.trans
      rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.1 hκ))
        (F.bounds V).1).trans (he V)
    unfold G
    rw [indicator_of_notMem h,mul_zero]
    exact mul_nonneg ((mul_nonneg (F.bounds V).1 (exp_pos _).le).trans (he V)) (exp_pos _).le
  have hi : Integrable G :=
    (hg.mul_const _).mono' htest.measurable.aestronglyMeasurable
      (ae_of_all _ fun V => by rw [norm_of_nonneg (hG V).1]; exact hb V)
  have hl := integral_mono hi (hg.mul_const _) hb
  rw [integral_mul_const] at hl


  have hf (y : ℝ) (hy : 0<y) : (∫ u, htest.reject (√(2*y) • u) ∂directions (n+2)) =
      (∫ u, F.reject (√(2*y) • u) ∂directions (n+2)) * I.indicator
        (fun y => 1 / (√(2*y))^n) y := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [directions_unit (0 : Fin (n+2))] with u hu
    simp only [htest,G,jacobian hu hy]
  apply le_trans _ hl
  change _ ≤ ∫ V, htest.reject V
  rw [polar_energy htest hi]
  apply le_of_eq
  congr 1
  have hsub : I ⊆ Ioi (0:ℝ) := fun _ h => zero_lt_one.trans_le (hz.trans h.1)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    (fun y hy => by rw [hf y hy.1,indicator_of_notMem hy.2,mul_zero,zero_mul])]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hp : 0 < y := hsub hy
  dsimp only
  rw [hf y hp,indicator_of_mem hy]
  field_simp

end CLRT.AngularMixture
