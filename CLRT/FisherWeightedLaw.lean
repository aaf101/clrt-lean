module

public import CLRT.FisherWeightedEvents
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
namespace Window

def move (b : ℝ) (p : Columns k) := (p.1,b • p.1+p.2)
def flipLine (p : Columns k) := (mirror p.2 p.1,p.2)

theorem move_meas (k : ℕ) (b : ℝ) : Measurable (move (k := k) b) := by
  unfold move;fun_prop

theorem flip_meas (k : ℕ) : Measurable (flipLine (k := k)) :=
  (mirror_meas.comp measurable_swap).prodMk measurable_snd

/-- Joint law of the uniform direction and the second column in `eq:fisher`. -/
def joint (k : ℕ) (b : ℝ) := ((directions k).prod (gaussian 0)).map (move b)

instance (k : ℕ) (b : ℝ) : IsProbabilityMeasure (joint k b) :=
  (Measure.isProbabilityMeasure_map_iff (move_meas k b).aemeasurable).mpr inferInstance

private def tilt (b : ℝ) (p : Columns k) :=
  exp (-(colSq (b • p.1))/2) * exp (colDot (b • p.1) p.2)

private theorem tilt_meas (k : ℕ) (b : ℝ) : Measurable (tilt (k := k) b) := by
  unfold tilt colSq colDot;fun_prop

private theorem tilt_integrable (k : ℕ) (b : ℝ) :
    Integrable (tilt b) ((directions k).prod (gaussian 0)) := by
  rw [integrable_prod_iff (tilt_meas k b).aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun u => (integrable_exp_dot (b • u)).const_mul (exp (-colSq (b • u)/2))),?_⟩
  refine (integrable_const (1:ℝ)).congr (ae_of_all _ (fun u => ?_))
  have ht := column_tilt (b • u) (measurable_const (a := (1:ℝ)))
  simp only [integral_const,probReal_univ,one_smul,one_mul] at ht
  simp only [tilt,norm_of_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le),integral_const_mul]
  exact ht

private theorem tilt_flip (b : ℝ) (p : Columns k) : tilt b (flipLine p) = tilt b p := by
  have h (u T : Fin k → ℝ) : colDot (b • u) T = b*colDot u T := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  obtain ⟨he,hf⟩ := (mirror_preserves p.2).2 p.1
  simp only [tilt,flipLine,h,colSq_smul,he,hf]

private theorem joint_tilt (b : ℝ) {g : Columns k → ℝ} (hm : Measurable g)
    (hg : ∀ p, ‖g p‖ ≤ 1) :
    (∫ p, g p ∂joint k b) =
      ∫ T, ∫ u, g (u,T)*tilt b (u,T) ∂directions k ∂gaussian 0 := by
  have hi := (tilt_integrable k b).bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ hg)
  have hi' := Integrable.of_bound (μ := (directions k).prod (gaussian 0))
    (hm.comp (move_meas k b)).aestronglyMeasurable 1 (ae_of_all _ fun p => hg (move b p))
  change Integrable (fun p => g (move b p)) _ at hi'
  rw [joint,integral_map_of_stronglyMeasurable (move_meas k b) hm.stronglyMeasurable,
    integral_prod _ hi',← integral_prod_symm _ hi,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  have hu : Measurable (fun T => g (u,T)) := hm.comp (measurable_const.prodMk measurable_id)
  have hx : Measurable (fun T => b • u + T) := measurable_const.add measurable_id
  have he := column_tilt (b • u) hu
  rw [← shifted_gaussian (b • u),integral_map_of_stronglyMeasurable hx hu.stronglyMeasurable,
    ← integral_const_mul] at he
  simpa only [move,Function.comp_apply,tilt,mul_left_comm (g _) (exp _)] using he

private theorem flip_integral (b : ℝ) {g : Columns k → ℝ} (hm : Measurable g)
    (hg : ∀ p, ‖g p‖ ≤ 1) :
    (∫ p, g (flipLine p) ∂joint k b) = ∫ p, g p ∂joint k b := by
  rw [joint_tilt b (g := fun p => g (flipLine p)) (hm.comp (flip_meas _))
        (fun p => hg _),joint_tilt b hm hg]
  refine integral_congr_ae (ae_of_all _ (fun T => ?_))
  have hT : Measurable (mirror T) := by
    unfold mirror lineUnit colSq colDot
    fun_prop
  have hf : Measurable (fun u => g (u,T)*tilt b (u,T)) :=
    (hm.mul (tilt_meas k b)).comp (measurable_id.prodMk measurable_const)
  have he := integral_map_of_stronglyMeasurable (μ := directions k) hT hf.stronglyMeasurable
  rw [(mirror_preserves T).1] at he
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae (ae_of_all _ (fun u => congrArg
    (fun x => g (flipLine (u,T))*x) (tilt_flip b (u,T)).symm))

/-- For fixed T, reflection of the latent direction preserves its density,
including the Gaussian tilt arising from the second column in `eq:fisher`. -/
theorem flip_preserving (k : ℕ) (b : ℝ) :
    MeasurePreserving (flipLine (k := k)) (joint k b) (joint k b) := by
  refine ⟨flip_meas k,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply (flip_meas _) hA,← ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,← measureReal_def,
    ← integral_indicator_one ((flip_meas _) hA),← integral_indicator_one hA]
  refine Eq.trans ?_ (flip_integral b (measurable_one.indicator hA) ?_)
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    by_cases h : flipLine p ∈ A
    · rw [indicator_of_mem (show p ∈ flipLine ⁻¹' A from h),indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (show p ∉ flipLine ⁻¹' A from h),indicator_of_notMem h]
  · intro p
    by_cases h : p ∈ A <;> simp [h]

end Window

end CLRT.Fisher

