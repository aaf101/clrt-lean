module

public import CLRT.PlugSingleLaw
public import CLRT.PolarGaussian
public import CLRT.UpperStripMoment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Topology Filter
namespace CLRT.PlugOne
open Conditional (gaussian)
variable {n k : ℕ} {a t h c σ : ℝ}

def radialWeight (t : ℝ) (X : Fin k → ℝ) := exp ((1-t)/2 * sqrt (colSq X)^2)

theorem radialWeight_formula (t : ℝ) (X : Fin k → ℝ) :
    radialWeight t X = exp ((1-t)*colSq X/2) := by
  have h : 0 ≤ colSq X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [radialWeight,sq_sqrt h,div_mul_eq_mul_div]

theorem radialWeight_int (k : ℕ) (ht : 0 < t) :
    Integrable (radialWeight t) (gaussian (0 : Fin k → ℝ)) := by
  simpa only [show radialWeight (k := k) t =
    (fun X => exp ((1-t)*colSq X/2)) from funext (radialWeight_formula t)] using
    Upper.central_integrable k (show 1-t < 1 by linarith)

theorem radialWeight_polar (t : ℝ) (u : Fin k → ℝ) (hu : colSq u = 1)
    (x : ℝ) (hx : 0 ≤ x) :
    radialWeight t (Polar.compose (u,x)) = exp ((1-t)*x/2) := by
  rw [radialWeight_formula,Polar.compose,colSq_smul,hu,mul_one,sq_sqrt hx]

private theorem radial_slice (f : Test (Fin k → ℝ)) (u : Fin k → ℝ) (hu : colSq u = 1)
    (ht : 0 < t) :
    (∫ x, f.reject ((sqrt t)⁻¹ • Polar.compose (u,x)) ∂chiSqLaw k) =
      (sqrt t)^k * ∫ x, radialWeight t (Polar.compose (u,x)) *
        f.reject (Polar.compose (u,x)) ∂chiSqLaw k := by
  have hf := f.measurable
  have hm : Measurable (fun x => f.reject ((sqrt t)⁻¹ • Polar.compose (u,x))) :=
    by unfold Polar.compose; fun_prop
  rw [chi_scale k (sqrt_pos.mpr ht) hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [chiSqLaw_nonneg k] with x hx
  rw [radialWeight_polar _ u hu x hx,sq_sqrt ht.le]
  simp only [Polar.compose,sqrt_mul ht.le,mul_smul,
    inv_smul_smul₀ (sqrt_pos.mpr ht).ne',mul_assoc]

private theorem radial_scale (j : Fin k) (f : Test (Fin k → ℝ)) (ht : 0 < t) :
    (∫ X, f.reject ((sqrt t)⁻¹ • X) ∂gaussian 0) =
      (sqrt t)^k * ∫ X, radialWeight t X * f.reject X ∂gaussian 0 := by
  let μ := (directions k).prod (chiSqLaw k)
  let g : Test (Fin k → ℝ) := ⟨fun X => f.reject ((sqrt t)⁻¹ • X),
    f.measurable.comp (by fun_prop : Measurable (fun X : Fin k → ℝ => (sqrt t)⁻¹ • X)),fun _ => f.bounds _⟩
  let h := fun X => radialWeight t X * f.reject X
  have hp : MeasurePreserving Polar.compose μ (gaussian 0) :=
    ⟨Polar.compose_measurable,Polar.gaussian_law j⟩
  have hi : Integrable h (gaussian 0) := by
    exact (f.mul_integrable (radialWeight_int k ht)).congr
      (ae_of_all _ fun _ => mul_comm _ _)
  have h₁ := (hp.integrable_comp (g.integrable _).aestronglyMeasurable).mpr (g.integrable _)
  have h₂ := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hm : Measurable h := by
    have hf := f.measurable
    unfold h radialWeight colSq
    fun_prop
  change (∫ X, g.reject X ∂gaussian 0) = (sqrt t)^k * ∫ X, h X ∂gaussian 0
  rw [← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable g.measurable.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hp.measurable hm.stronglyMeasurable]
  unfold μ
  change (∫ p, (g.reject ∘ Polar.compose) p ∂(directions k).prod (chiSqLaw k)) =
    (sqrt t)^k * ∫ p, (h ∘ Polar.compose) p ∂(directions k).prod (chiSqLaw k)
  rw [integral_prod _ h₁,integral_prod _ h₂,← integral_const_mul]
  exact integral_congr_ae ((directions_unit j).mono fun u hu => radial_slice f u hu ht)

theorem scale_weight_integrable (v : Fin k → ℝ) (ht : 0 < t) :
    Integrable (fun p => radialWeight t p.1) (columnsLaw 0 v) :=
  (radialWeight_int k ht).comp_fst (gaussian v)

/-- The null Gaussian scale family supplies all exponential tilts of
the squared radius at relative precision t. The second mean is fixed. -/
theorem scale_power (j : Fin k) (u v : Fin k → ℝ) (τ : Test (Columns k)) (ht : 0 < t) :
    power (law u v) τ (0,(sqrt t)⁻¹) = (sqrt t)^k *
      ∫ p, radialWeight t p.1 * τ.reject p ∂columnsLaw 0 v := by
  let g : Test (Columns k) :=
    ⟨fun p => τ.reject ((sqrt t)⁻¹ • p.1,p.2),
      τ.measurable.comp (by fun_prop :
        Measurable (fun p : Columns k => ((sqrt t)⁻¹ • p.1,p.2))),fun _ => τ.bounds _⟩
  have hi : Integrable (fun p => radialWeight t p.1 * τ.reject p) (columnsLaw 0 v) :=
    (τ.mul_integrable (scale_weight_integrable v ht)).congr (ae_of_all _ fun _ => mul_comm _ _)
  simp only [power,law,zero_div,zero_smul,
    integral_map_of_stronglyMeasurable (by fun_prop :
      Measurable (fun p : Columns k => ((sqrt t)⁻¹ • p.1,p.2))) τ.measurable.stronglyMeasurable]
  change (∫ p, g.reject p ∂columnsLaw 0 v) = _
  unfold columnsLaw
  rw [integral_prod_symm _ (g.integrable _),integral_prod_symm _ hi,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  let f : Test (Fin k → ℝ) := ⟨fun S => τ.reject (S,T),
    τ.measurable.comp (measurable_id.prodMk measurable_const),fun _ => τ.bounds _⟩
  exact radial_scale j f ht

theorem scale_tie (j : Fin k) (u v : Fin k → ℝ) {φ ψ : Test (Columns k)}
    (h : ∀ σ : ℝ, 0 < σ → power (law u v) ψ (0,σ) = power (law u v) φ (0,σ))
    (t : ℝ) (ht : 0 < t) :
    (∫ p, radialWeight t p.1 * (φ.reject p - ψ.reject p) ∂columnsLaw 0 v) = 0 := by
  have hi (τ : Test (Columns k)) :
      Integrable (fun p => radialWeight t p.1 * τ.reject p) (columnsLaw 0 v) :=
    (τ.mul_integrable (scale_weight_integrable v ht)).congr (ae_of_all _ fun _ => mul_comm _ _)
  have he := h (sqrt t)⁻¹ (by positivity)
  rw [scale_power j u v _ ht,scale_power j u v _ ht] at he
  simp only [mul_sub,integral_sub (hi φ) (hi ψ)]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity : (sqrt t)^k ≠ 0) he.symm)

theorem null_ac (j : Fin k) (u v : Fin k → ℝ) (hσ : 0 < σ) :
    law u v (0,σ) ≪ columnsLaw 0 v := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  let τ : Test (Columns k) :=
    ⟨A.indicator 1,measurable_one.indicator hA,fun _ => by
      simp only [indicator,Pi.one_apply]; split <;> simp⟩
  let t := (σ⁻¹)^2
  have ht : 0 < t := by unfold t; positivity
  have hh : (sqrt t)⁻¹ = σ := by
    unfold t
    rw [sqrt_sq (by positivity),inv_inv]
  have he := scale_power j u v τ ht
  have hz : (∫ p, radialWeight t p.1 * τ.reject p ∂columnsLaw 0 v) = 0 := by
    apply integral_eq_zero_of_ae
    have ha : ∀ᵐ p ∂columnsLaw 0 v, p ∉ A := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h0
    exact ha.mono fun p hp => by simp [τ,hp]
  rw [hh,hz,mul_zero] at he
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [← integral_indicator_one hA]
  exact he

theorem law_ac (j : Fin k) (u v : Fin k → ℝ) (a : ℝ) (hσ : 0 < σ) :
    law u v (a,σ) ≪ columnsLaw 0 0 := by
  have ha : law u v (a,σ) ≪ law u v (0,σ) :=
    ((Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _)).map
      (show Measurable (fun p : Columns k => (σ • p.1,p.2)) by fun_prop)
  exact (ha.trans (null_ac j u v hσ)).trans
    ((Conditional.gaussian_ac _ _).prod (Conditional.gaussian_ac _ _))

end CLRT.PlugOne

