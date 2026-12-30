module

public import CLRT.ReserveLikelihoodDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Change of measure for the length of the second column in `sec:invariant`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CLRT.Reserve
open Oracle Conditional

variable {n : ℕ} {a b α : ℝ} {u : Fin (n+2) → ℝ} {ψ φ : Test Data}
  {Δ : ℝ → ℝ × ℝ → ℝ}

private def radial (n : ℕ) (b t : ℝ) :=
  sphereF (0:Fin (n+2)) ((b*t)^2)

private theorem mr (n : ℕ) (b : ℝ) : Measurable (radial n b) :=
  (sphereF_measurable _).comp ((measurable_const.mul measurable_id).pow_const 2)

private theorem r_eq (S T : Fin (n+2) → ℝ) (b : ℝ) :
    directionalK 0 0 b (S,T) = radial n b (Real.sqrt (colSq T)) := by
  simp [directionalK,radial,fitColumn_sq,mul_pow,Real.sq_sqrt (show 0 ≤ colSq T from Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem r_int (n : ℕ) (b : ℝ) :
    Integrable (fun T : Fin (n+2) → ℝ => radial n b (Real.sqrt (colSq T))) (gaussian 0) := by
  apply (directionalK_integrable (0 : Fin (n+2)) 0 b).integral_prod_right.congr
  exact ae_of_all _ fun T => by simp [r_eq]

private theorem radius_measurable (n : ℕ) :
    Measurable (fun T : Fin (n+2) → ℝ => Real.sqrt (colSq T)) := by
  unfold colSq
  fun_prop

private theorem tilt_indicator (hu : colSq u = 1) (b : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ T, A.indicator (1 : ℝ → ℝ) (Real.sqrt (colSq T)) ∂gaussian (b • u)) =
    Real.exp (-(b^2)/2) * ∫ T : Fin (n+2) → ℝ, A.indicator (1 : ℝ → ℝ)
      (Real.sqrt (colSq T)) * radial n b (Real.sqrt (colSq T)) ∂gaussian 0 := by
  let τ : Test Data := ⟨fun p => A.indicator (1 : ℝ → ℝ) (Real.sqrt (coordQ p)),
    (measurable_one.indicator hA).comp coordQ_measurable.sqrt,fun p => by
      simp only [indicator, Pi.one_apply]
      split <;> simp⟩
  have e := average_tilt 0 0 b hu τ
  simp only [meanPower, columnsLaw, asTest, Function.comp_apply, τ,
    show ∀ p : Columns (n+2), coordQ (statistic p) = colSq p.2 from fun _ => rfl,
    show ∀ p : Columns (n+2), directionalK 0 0 b p = _ from fun p => r_eq p.1 p.2 b,
    zero_pow (by decide : 2 ≠ 0), zero_add] at e
  rw [integral_fun_snd (fun T => A.indicator (1 : ℝ → ℝ) (Real.sqrt (colSq T))),
    integral_fun_snd (fun T => A.indicator (1 : ℝ → ℝ) (Real.sqrt (colSq T)) *
      radial n b (Real.sqrt (colSq T)))] at e
  simpa only [probReal_univ,one_smul,neg_div] using e

private theorem radius_law (hu : colSq u = 1) (b : ℝ) :
    (gaussian (b • u)).map (fun T => Real.sqrt (colSq T)) =
      ((gaussian (0 : Fin (n+2) → ℝ)).map (fun T => Real.sqrt (colSq T))).withDensity
        (fun t => ENNReal.ofReal (Real.exp (-(b^2)/2) * radial n b t)) := by
  let μ := (gaussian (0 : Fin (n+2) → ℝ)).map (fun T => Real.sqrt (colSq T))
  have hi : Integrable (radial n b) μ :=
    (integrable_map_measure (mr n b).aestronglyMeasurable
      (radius_measurable n).aemeasurable).mpr (r_int n b)
  have hm := radius_measurable n
  ext A hA
  have hf : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hA
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    ((hi.const_mul (Real.exp (-(b^2)/2))).integrableOn) (ae_of_all _ fun t =>
      (mul_pos (Real.exp_pos _) (sphereF_pos _ (sq_nonneg _))).le),
    ← integral_indicator hA, ← ENNReal.ofReal_toReal
      (measure_ne_top ((gaussian (b • u)).map (fun T => Real.sqrt (colSq T))) A)]
  congr 1
  change ((gaussian (b • u)).map _).real A = _
  rw [← integral_indicator_one hA, integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable,
    tilt_indicator hu b hA,← integral_const_mul]
  unfold μ
  rw [integral_map_of_stronglyMeasurable hm
    ((show Measurable (fun t => Real.exp (-(b^2)/2) * radial n b t) from
      measurable_const.mul (mr n b)).indicator hA).stronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun T => by simp [indicator]

/-- `sec:invariant`. Dividing by the radial likelihood cancels the
noncentrality of the outer measure, leaving a Gaussian constant. -/
theorem tilted_radius (hu : colSq u = 1) (b : ℝ)
    {g : ℝ → ℝ} (hm : Measurable g)
    (hi : Integrable (fun T : Fin (n+2) → ℝ => g (Real.sqrt (colSq T))) (gaussian 0)) :
    let G := fun T => g (Real.sqrt (colSq T)) /
      sphereF (0:Fin (n+2)) ((b*Real.sqrt (colSq T))^2)
    Integrable G (gaussian (b • u)) ∧ (∫ T, G T ∂gaussian (b • u)) =
      Real.exp (-(b^2)/2) * ∫ T : Fin (n+2) → ℝ, g (Real.sqrt (colSq T)) ∂gaussian 0 := by
  let R := fun T : Fin (n+2) → ℝ => Real.sqrt (colSq T)
  let F := fun t => g t / radial n b t
  let c := Real.exp (-(b^2)/2)
  let w := fun t => ENNReal.ofReal (c * radial n b t)
  have hw : Measurable w := (measurable_const.mul (mr n b)).ennreal_ofReal
  have hfin (t) : w t < ⊤ := ENNReal.ofReal_lt_top
  have hF : Measurable F := hm.div (mr n b)
  have he (t) : (w t).toReal • F t = c * g t := by
    have hr : 0 < radial n b t := sphereF_pos _ (sq_nonneg _)
    simp only [w,F,ENNReal.toReal_ofReal (mul_pos (show 0 < c from Real.exp_pos _) hr).le,smul_eq_mul]
    field_simp
  have hR := radius_measurable n
  have hh : Integrable g ((gaussian 0).map R) :=
    (integrable_map_measure hm.aestronglyMeasurable hR.aemeasurable).mpr hi
  change Integrable (F ∘ R) (gaussian (b • u)) ∧
    (∫ T, F (R T) ∂gaussian (b • u)) = c * ∫ T, g (R T) ∂gaussian 0
  unfold R
  rw [← integrable_map_measure hF.aestronglyMeasurable hR.aemeasurable,
    ← integral_map_of_stronglyMeasurable hR hF.stronglyMeasurable, radius_law hu b,
    integrable_withDensity_iff_integrable_smul' hw (ae_of_all _ hfin),
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ hfin)]
  simp only [he]
  exact ⟨hh.const_mul c, by rw [integral_const_mul,
    integral_map_of_stronglyMeasurable hR hm.stronglyMeasurable]⟩

end CLRT.Reserve
