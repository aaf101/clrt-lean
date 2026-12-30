module

public import CLRT.PlugAngleReference
public import CLRT.PolarChangeFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shifted normal and hyperbolic cosine tilt in `sec:plugangle`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle Estimated

variable {n N : ℕ} {a b d r : ℝ} {F : ℝ → ℝ → ℝ}

private theorem integrable_shift_exp {f : (Fin N → ℝ) → ℝ} (m : Fin N → ℝ)
    (hm : Measurable f) (hi : Integrable f (gaussian m)) :
    Integrable (fun v => f v * exp (colDot m v)) (gaussian 0) := by
  have hg : Integrable (fun v => (|f v| + 1) * exp (colDot m v)) (gaussian 0) := by
    by_contra hn
    have h : 0 < ∫ v, |f v| + 1 ∂gaussian m :=
      angle_strict (hi.abs.add (integrable_const _))
        (ae_of_all _ fun _ => by positivity)
    rw [column_tilt m (f := fun v => |f v| + 1) ((continuous_abs.measurable.comp hm).add measurable_const),integral_undef hn,mul_zero] at h
    exact lt_irrefl _ h
  have he : Measurable (fun v => f v * exp (colDot m v)) := by unfold colDot; fun_prop
  refine hg.mono' he.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le


theorem shift_cosh {f : (Fin (n+1) → ℝ) → ℝ} {c : ℝ}
    (hm : Measurable f) (he : ∀ v, f (-v) = f v)
    (hi : Integrable f (gaussian (Pi.single 0 c))) :
    Integrable (fun v => f v * cosh (c * v 0)) (gaussian 0) ∧
    (∫ v, f v ∂gaussian (Pi.single 0 c)) =
      exp (-(colSq (Pi.single (0 : Fin (n+1)) c))/2) *
        ∫ v, f v * cosh (c * v 0) ∂gaussian 0 := by
  let m : Fin (n+1) → ℝ := Pi.single 0 c
  let g := fun v => f v * exp (colDot m v)
  have hg : Measurable g := by unfold g colDot; fun_prop
  have hi' : Integrable g (gaussian 0) := integrable_shift_exp m hm hi
  have hn := ((Favor.neg_pres (n+1)).integrable_comp hi'.aestronglyMeasurable).mpr hi'
  have hs : (fun v => f v * cosh (c * v 0)) = fun v => (g v + (g ∘ Neg.neg) v) / 2 := by
    funext v
    simp [g,m,colDot,Pi.single_apply,ite_mul,he,cosh_eq]
    ring
  have h := integral_map_of_stronglyMeasurable (μ := gaussian 0)
    (Favor.neg_pres (n+1)).measurable hg.stronglyMeasurable
  rw [(Favor.neg_pres (n+1)).map_eq] at h
  rw [hs]
  refine ⟨(hi'.add hn).div_const _,?_⟩
  rw [column_tilt m hm,integral_div,integral_add hi' hn]
  change _ * (∫ v, g v ∂gaussian 0) = _ * (((∫ v, g v ∂gaussian 0) +
    (∫ v, g (-v) ∂gaussian 0)) / 2)
  rw [← h]
  ring


def response (n : ℕ) (r b : ℝ) (F : ℝ → ℝ → ℝ) (v : Fin (n+1) → ℝ) :=
  centered (n+1) r F (b^2 * colSq v) ((v 0)^2 / colSq v)

theorem response_measurable (n : ℕ) (r b : ℝ) (hm : Measurable (Function.uncurry F)) :
    Measurable (response n r b F) := by
  have h : Measurable (fun v : Fin (n+1) → ℝ => (b^2 * colSq v,(v 0)^2 / colSq v)) := by
    unfold colSq; fun_prop
  exact (centered_measurable (n+1) r hm).comp h

private theorem response_neg (n : ℕ) (r b : ℝ) (F : ℝ → ℝ → ℝ) (v : Fin (n+1) → ℝ) :
    response n r b F (-v) = response n r b F v := by
  simp [response,colSq]

private theorem sphere_fixed (n : ℕ) (r b c : ℝ) (hm : Measurable (Function.uncurry F))
    {q : ℝ} (hq : 0 < q) :
    (∫ v, response n r b F (Polar.compose (v,q)) * cosh (c * Polar.compose (v,q) 0)
      ∂directions (n+1)) =
    ∫ s, centered (n+1) r F (b^2 * q) s * tilt (|c| * √q) s ∂refLaw (n+1) := by
  have h : Measurable (fun s => centered (n+1) r F (b^2 * q) s) :=
    (centered_measurable (n+1) r hm).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable (fun s => centered (n+1) r F (b^2 * q) s * tilt (|c| * √q) s) :=
    h.mul (by unfold tilt; fun_prop)
  rw [refLaw,integral_map_of_stronglyMeasurable (by fun_prop) hg.stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [directions_unit (0 : Fin (n+1))] with v hv
  simp only [response,Polar.compose,colSq_smul,hv,sq_sqrt hq.le,mul_one,Pi.smul_apply,
    smul_eq_mul,mul_pow,tilt,sqrt_sq_eq_abs]
  rw [mul_div_cancel_left₀ _ hq.ne',← cosh_abs (c * (√q * v 0)),abs_mul,abs_mul,
    abs_of_pos (sqrt_pos_of_pos hq),mul_assoc]

theorem angle_chi_pos (n : ℕ) : ∀ᵐ q ∂chiSqLaw (n+1), 0 < q := by
  unfold chiSqLaw
  have hm : Measurable (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  rw [ae_map_iff hm.aemeasurable measurableSet_Ioi]
  exact norm_positive_ae 0


/-- Conditional on the first QR length in `sec:plugangle`, the remaining tilted
angle has a positive gain exactly for nonzero shift in the first coordinate. -/
theorem response_gain (hN : 2 ≤ n+1) (hr : 0 < r) (hr' : 16*r < 1/((n+1:ℕ):ℝ))
    {c : ℝ} (hb : b ≠ 0) (hm : Measurable (Function.uncurry F))
    (hf : ∀ d > 0, StrictMonoOn (F d) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) (F d) ∧
      ContinuousOn (F d) (Icc 0 1))
    (hi : Integrable (response n r b F) (gaussian (Pi.single 0 c))) :
    (c = 0 → (∫ v, response n r b F v ∂gaussian (Pi.single 0 c)) = 0) ∧
    (c ≠ 0 → 0 < ∫ v, response n r b F v ∂gaussian (Pi.single 0 c)) := by
  obtain ⟨hi',he⟩ := shift_cosh (response_measurable n r b hm) (response_neg n r b F) hi
  let f := fun v => response n r b F v * cosh (c * v 0)
  have hfm : Measurable f := (response_measurable n r b hm).mul (by fun_prop)
  have hp : MeasurePreserving Polar.compose
      ((directions (n+1)).prod (chiSqLaw (n+1))) (gaussian 0) :=
    ⟨Polar.compose_measurable,Polar.gaussian_law 0⟩
  have hi'' := (hp.integrable_comp hfm.aestronglyMeasurable).mpr hi'
  have hres :
      (c = 0 → (∫ v, f v ∂gaussian 0) = 0) ∧
      (c ≠ 0 → 0 < ∫ v, f v ∂gaussian 0) := by
    rw [← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable hfm.stronglyMeasurable,
      integral_prod_symm (fun p => f (Polar.compose p)) hi'']
    apply angle_integrate hi''.integral_prod_right
    filter_upwards [angle_chi_pos n] with q hq
    have hh := centered_gain (F := F) hN hr hr' (c := |c| * √q) (by positivity)
      (hf (b^2*q) (by positivity))
    simp only [Function.comp_apply,f,sphere_fixed n r b c hm hq]
    exact ⟨fun h => hh.1 (by simp [h]),fun h => hh.2 (by positivity)⟩
  rw [he]
  exact ⟨fun h => mul_eq_zero.mpr (Or.inr (hres.1 h)),fun h => mul_pos (exp_pos _) (hres.2 h)⟩

end CLRT.Plug

