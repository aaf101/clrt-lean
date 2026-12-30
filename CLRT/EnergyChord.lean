module
public import CLRT.EnergyGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The integral along a chord between reflected directions (`eq:fisher`). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Energy
open Conditional (gaussian)
open Window NormedSpace
variable {k n : ℕ} {f : (Fin k → ℝ) → ℝ} {A : ℝ≥0}
  {α a b s : ℝ} {u v : Fin k → ℝ}

def segment (u v : Fin k → ℝ) (s : ℝ) := u + s • (v-u)

def point (u v : Fin k → ℝ) (s : ℝ) :=
  if colSq (segment u v s) = 0 then u else direction (segment u v s)

theorem point_meas (k : ℕ) :
    Measurable (fun p : Columns k × ℝ => point p.1.1 p.1.2 p.2) := by
  have hm : Measurable (fun p : Columns k × ℝ => segment p.1.1 p.1.2 p.2) := by
    unfold segment; fun_prop
  exact Measurable.ite (measurableSet_eq_fun
    ((by unfold colSq; fun_prop : Measurable (colSq (ι:= Fin k))).comp hm) measurable_const)
    (measurable_fst.comp measurable_fst) (direction_measurable.comp hm)


theorem point_unit (hu : colSq u = 1) (v : Fin k → ℝ) (s : ℝ) : colSq (point u v s) = 1 := by
  unfold point
  split
  · exact hu
  · next hn =>
    have hp : 0 < colSq (segment u v s) := lt_of_le_of_ne (by unfold colSq; positivity) (Ne.symm hn)
    rw [direction,colSq_smul,inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hn]

private theorem seg_lower (hu : colSq u = 1) (hd : √(colSq (u-v)) ≤ 1/2)
    (hs : s ∈ Icc (0:ℝ) 1) :
    1/4 < ‖(toLp 2 (segment u v s) : Vec k)‖ := by
  let x : Vec k := toLp 2 u
  let y : Vec k := toLp 2 v
  have hx : ‖x‖ = 1 := unit_vec hu
  have hy : ‖y-x‖ ≤ 1/2 := by rw [norm_sub_rev]; exact (vec_norm (u-v)).trans_le hd
  have he : ‖s • (y-x)‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hy
  change 1/4 < ‖x+s • (y-x)‖
  have h := norm_sub_le (x+s • (y-x)) (s • (y-x))
  rw [add_sub_cancel_right] at h
  linarith

def along (f : (Fin k → ℝ) → ℝ) (u v : Fin k → ℝ) (s : ℝ) :=
  lift f (toLp 2 (segment u v s))

private theorem ac (hf : Lip f A) (hu : colSq u = 1) (hd : √(colSq (u-v)) ≤ 1/2) :
    AbsolutelyContinuousOnInterval (along f u v) 0 1 := by
  let g := fun s => (toLp 2 (segment u v s) : Vec k)
  let y : Vec k := toLp 2 (v-u)
  have hg : LipschitzOnWith ‖y‖₊ g (uIcc 0 1) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
    intro s _ t _
    change ‖((toLp 2 u : Vec k) + s • y) - (toLp 2 u + t • y)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm,coe_nnNorm]
  have hm : MapsTo g (uIcc 0 1) {v | 1/4 < ‖v‖} := by
    rw [uIcc_of_le zero_le_one]; intro s hs; exact seg_lower hu hd hs
  exact ((hf.shell (by norm_num : (0:ℝ) < 1/4)).comp hg hm).absolutelyContinuousOnInterval

private theorem along_bound (hu : colSq u = 1) (hd : √(colSq (u-v)) ≤ 1/2)
    (hs : s ∈ Icc (0:ℝ) 1) (hf : DifferentiableAt ℝ (lift f) (toLp 2 (point u v s))) :
    ‖deriv (along f u v) s‖ ≤ 4*√(colSq (u-v))*gradient f (point u v s) := by
  let r := ‖(toLp 2 (segment u v s) : Vec k)‖
  have hr : 1/4 < r := seg_lower hu hd hs
  have hp : 0 < r := by linarith
  have hn : colSq (segment u v s) ≠ 0 := by
    intro he; unfold r at hp; rw [vec_norm,he,sqrt_zero] at hp; exact lt_irrefl _ hp
  let y : Vec k := toLp 2 (v-u)
  let g := fun t : ℝ => r⁻¹ • (toLp 2 (segment u v t) : Vec k)
  have he : (toLp 2 (point u v s) : Vec k) = g s := by
    rw [point,ite_eq_right hn,to_direction]; rfl
  have hdg : HasDerivAt g (r⁻¹ • y) s := by
    have hg := ((hasDerivAt_id' s).smul_const y).const_add (toLp 2 u : Vec k)
    rw [one_smul] at hg
    exact hg.const_smul (r⁻¹)
  have heq : along f u v = lift f ∘ g := by
    ext t; simp [along,lift,g,normalize_smul_of_pos (inv_pos.mpr hp)]
  rw [he] at hf
  rw [heq,(hf.hasFDerivAt.comp_hasDerivAt s hdg).deriv,gradient,he]
  refine ((fderiv ℝ (lift f) (g s)).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_comm]
  have hy : ‖y‖ = √(colSq (u-v)) := by rw [← vec_norm]; exact norm_sub_rev _ _
  rw [hy]
  gcongr
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith

def alongEnergy (f : (Fin k → ℝ) → ℝ) (u v : Fin k → ℝ) (s : ℝ) :=
  gradient f (point u v s)^2

theorem along_meas (f : (Fin k → ℝ) → ℝ) :
    Measurable (fun p : Columns k × ℝ => alongEnergy f p.1.1 p.1.2 p.2) :=
  ((gradient_meas f).comp (point_meas k)).pow_const 2

theorem Lip.integrable (hf : Lip f A) (hu : colSq u = 1) (v : Fin k → ℝ) :
    IntegrableOn (alongEnergy f u v) (Ioc (0:ℝ) 1) := by
  refine Integrable.of_bound ((along_meas f).comp
    (measurable_const (a:=(u,v)) |>.prodMk measurable_id)).aestronglyMeasurable ((4*(A:ℝ))^2) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,alongEnergy,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf.bound (point_unit hu v s)) 2

/-- Estimate each short chord by its integrated squared gradient. -/
theorem chord_bound (hf : Lip f A) (hu : colSq u = 1) (hv : colSq v = 1)
    (hd : √(colSq (u-v)) ≤ 1/2)
    (ha : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      DifferentiableAt ℝ (lift f) (toLp 2 (point u v s))) :
    (f u - f v)^2 ≤ 16 * colSq (u-v) * ∫ s in Ioc (0:ℝ) 1, alongEnergy f u v s := by
  have h := ac hf hu hd
  have he := h.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  have h₀ : along f u v 0 = f u := by
    simp [along,segment,lift,normalize_eq_self_of_norm_eq_one (unit_vec hu)]
  have h₁ : along f u v 1 = f v := by
    simp [along,segment,lift,normalize_eq_self_of_norm_eq_one (unit_vec hv)]
  rw [h₀,h₁] at he
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    h.intervalIntegrable_deriv
  have hg := (hf.integrable hu v).const_mul (16*colSq (u-v))
  have hc : IntegrableOn (fun _ : ℝ => (f v-f u)^2) (Ioc (0:ℝ) 1) := integrableOn_const
    (by finiteness)
  have hh := integral_mono_ae (hi.const_mul (2*(f v-f u))) (hc.add hg)
  rw [integral_const_mul,he,integral_add' hc hg,integral_const_mul,
    setIntegral_const,volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul] at hh
  apply le_of_not_gt
  intro hlt
  have hs := lt_irrefl _ (lt_of_le_of_lt (hh ?_) (by linarith only [hlt]))
  · exact hs
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with s hs ht
  have hb := pow_le_pow_left₀ (norm_nonneg _) (along_bound hu hd ⟨ht.1.le,ht.2⟩ hs) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,sq_sqrt (by unfold colSq; positivity)] at hb
  simp only [Pi.add_apply,alongEnergy]
  nlinarith only [hb,sq_nonneg (deriv (along f u v) s - (f v-f u))]

end CLRT.Fisher.Energy
