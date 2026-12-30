module

public import CLRT.EigenMode
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identification and simplicity of the even eigenmodes in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

theorem weight_deriv (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
  unfold weight
  convert (((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 2).exp using 1
  norm_num
  ring

theorem solution_slope (f : H C) : Continuous (deriv (solution f)) := by
  rw [show deriv (solution f) = _ from funext (fun x => (solution_hasDeriv f x).deriv)]
  exact (integrand_cont f).neg

theorem solution_flux (f : H C) (x : ℝ) :
    weight x * deriv (solution f) x = -2 * ⟪step C x,f⟫ := by
  rw [(solution_hasDeriv f x).deriv]
  field_simp [(weight_pos x).ne']

theorem green_eigen_ae (hC : 0 < C) {f : H C} (he : green C f = a • f) (ha : 0 < a) :
    (fun x => f x) =ᵐ[law C] (fun x => a⁻¹ * solution f x) := by
  have h := green_solution hC f
  rw [he] at h
  filter_upwards [h,Lp.coeFn_smul a f] with x hx h₁
  rw [← hx,h₁,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ ha.ne']


theorem step_rep {f : H C} {g : ℝ → ℝ} (hg : (fun y => f y) =ᵐ[law C] g)
    (hx : x ∈ Icc 0 C) :
    ⟪step C x,f⟫ = ∫ z in (0:ℝ)..x, weight z * g z := by
  rw [step_interval f hx,intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1]
  apply integral_congr_ae
  have ht : Ioc (0:ℝ) x ⊆ Icc 0 C := fun _ h => ⟨h.1.le,h.2.trans hx.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ht (law_ae_iff.mp hg)] with y hy
  rw [hy]

theorem eigen_flux (hC : 0 < C) {f : H C} (he : green C f = a • f) (ha : 0 < a)
    (hx : x ∈ Ioo 0 C) :
    HasDerivAt (fun y => weight y * deriv (solution f) y)
      (-2 * a⁻¹ * weight x * solution f x) x := by
  have hc : Continuous (fun z => weight z * (a⁻¹ * solution f z)) :=
    weight_cont.mul (continuous_const.mul (solution_cont f))
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht := hd.const_mul (-2)
  rw [show -2 * a⁻¹ * weight x * solution f x = -2 * (weight x * (a⁻¹ * solution f x))
      from by ring]
  apply ht.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  rw [solution_flux,step_rep (green_eigen_ae hC he ha) (Ioo_subset_Icc_self hz)]


private theorem flux_unique {g p : ℝ → ℝ}
    (ha : 0 < a) (hg : Continuous g) (hp : Continuous p)
    (hg₀ : g 0 = 0) (hp₀ : p 0 = 0)
    (hg' : ∀ x ∈ Ioo 0 C, HasDerivAt g (p x / weight x) x)
    (hp' : ∀ x ∈ Ioo 0 C, HasDerivAt p (-2*a*weight x*g x) x)
    (hx : x ∈ Icc 0 C) : g x = 0 := by
  let E := fun t => p t ^2 + 2*a*(weight t)^2*(g t)^2
  have hc : Continuous E := hp.pow 2 |>.add
    ((continuous_const.mul (weight_cont.pow 2)).mul (hg.pow 2))
  have hd (y : ℝ) (hy : y ∈ interior (Icc 0 C)) :
      HasDerivAt E (-4*a*y*weight y^2*g y^2) y := by
    rw [interior_Icc] at hy
    have h := ((hp' y hy).fun_pow 2).add
      ((((weight_deriv y).fun_pow 2).const_mul (2*a)).fun_mul ((hg' y hy).fun_pow 2))
    convert h using 1
    norm_num
    field_simp [(weight_pos y).ne']
    ring
  have hm : AntitoneOn E (Icc 0 C) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
      (fun y hy => (hd y hy).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hy' := hy.1
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hy'.le) (sq_nonneg _)) (sq_nonneg _)
  have h := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only [E,hp₀,hg₀,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero] at h
  by_contra ht
  have hw := weight_pos x
  exact h.not_gt (by positivity)


theorem mode_flux (a x : ℝ) : HasDerivAt (fun y => weight y * deriv (mode a) y)
    (-2*a*weight x*mode a x) x := by
  convert (weight_deriv x).fun_mul ((mode_C2 a).differentiable_deriv_two x).hasDerivAt using 1
  linarith only [congrArg (fun t => weight x * t) (mode_ode a x)]

/-- Neumann uniqueness identifies every eigenvector with the even Kummer solution
up to its initial value, `eq:profile`. -/
theorem eigen_solution (hC : 0 < C) {f : H C} (he : green C f = a • f) (ha : 0 < a)
    (hx : x ∈ Icc 0 C) : solution f x = solution f 0 * mode a⁻¹ x := by
  let g := fun y => solution f y - solution f 0 * mode a⁻¹ y
  let p := fun y => weight y * deriv (solution f) y -
    solution f 0 * (weight y * deriv (mode a⁻¹) y)
  have hg : Continuous g := (solution_cont f).sub (continuous_const.mul (mode_cont _))
  have hp : Continuous p := (weight_cont.mul (solution_slope f)).sub
    (continuous_const.mul (weight_cont.mul ((mode_C2 _).continuous_deriv (by norm_num))))
  apply sub_eq_zero.mp
  apply flux_unique (g := g) (p := p) (inv_pos.mpr ha) hg hp
    (by simp [g,mode_zero]) (by simp [p,mode_left,neumann hC]) _ _ hx
  · intro y _
    have hd := (solution_hasDeriv f y).differentiableAt.hasDerivAt.sub
      (((mode_diff a⁻¹) y).hasDerivAt.const_mul (solution f 0))
    convert hd using 1
    unfold p
    field_simp [(weight_pos y).ne']
  · intro y hy
    have hd := (eigen_flux hC he ha hy).sub ((mode_flux a⁻¹ y).const_mul (solution f 0))
    convert hd using 1
    unfold g
    ring


def base (C a : ℝ) : H C := (mem_H C (mode_cont a)).toLp (mode a)

theorem base_ae (C a : ℝ) : (fun x => base C a x) =ᵐ[law C] mode a :=
  (mem_H C (mode_cont a)).coeFn_toLp

theorem eigen_simplicity (hC : 0 < C) {f : H C} (he : green C f = a • f) (ha : 0 < a) :
    f = (a⁻¹ * solution f 0) • base C a⁻¹ := by
  apply Lp.ext
  filter_upwards [green_eigen_ae hC he ha,law_ae C,base_ae C a⁻¹,
    Lp.coeFn_smul (a⁻¹ * solution f 0) (base C a⁻¹)] with y hy hy' hg hh
  rw [hy,eigen_solution hC he ha hy',hh,Pi.smul_apply,smul_eq_mul,hg,mul_assoc]

theorem eigen_root (hC : 0 < C) {f : H C} (he : green C f = a • f) (hf : f ≠ 0) :
    Root C a⁻¹ := by
  have ha := eigen_pos hC hf he
  have h₀ : solution f 0 ≠ 0 := by
    intro h
    exact hf ((eigen_simplicity hC he ha).trans (by rw [h,mul_zero,zero_smul]))
  exact ⟨inv_pos.mpr ha,(mul_eq_zero.mp
    ((eigen_solution hC he ha (right_mem_Icc.mpr hC.le)).symm.trans
      (solution_end f))).resolve_left h₀⟩

theorem base_total (hC : 0 < C) (f : H C) (hf : ∀ a, Root C a → ⟪f,base C a⟫ = 0) :
    f = 0 := by
  apply modes_total hC
  intro a g ha hg he
  rw [eigen_simplicity hC he ha,inner_smul_right,hf _ (eigen_root hC he hg),mul_zero]


theorem base_deriv (hx : x ∈ Icc 0 C) (ha : 0 < a) :
    2/weight x * ⟪step C x,base C a⟫ = -a⁻¹ * deriv (mode a) x := by
  rw [step_rep (base_ae C a) hx]
  have hc : Continuous (fun y => -2*a*weight y*mode a y) :=
    (continuous_const.mul weight_cont).mul (mode_cont _)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => weight y * deriv (mode a) y) (fun y _ => mode_flux a y)
      (hc.intervalIntegrable 0 x)
  simp only [mode_left,mul_zero,sub_zero,mul_assoc] at hd
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hd
  field_simp [ha.ne',(weight_pos x).ne']
  linarith only [hd]

theorem root_eigen (hC : 0 < C) (ha : Root C a) :
    green C (base C a) = a⁻¹ • base C a := by
  apply Lp.ext
  filter_upwards [law_ae C,green_solution hC (base C a),base_ae C a,
    Lp.coeFn_smul a⁻¹ (base C a)] with x hx h he h'
  rw [h,h',Pi.smul_apply,smul_eq_mul,he,solution]
  have ht := (mode_C2 a).continuous_deriv (by norm_num)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (mode_diff a x).hasDerivAt) (ht.intervalIntegrable x C)
  rw [ha.2,zero_sub] at hd
  have hu : (∫ r in x..C, -a⁻¹ * deriv (mode a) r) = a⁻¹ * mode a x := by
    rw [intervalIntegral.integral_const_mul,hd,neg_mul_neg]
  refine Eq.trans ?_ hu
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.2] at hy
  exact base_deriv ⟨hx.1.trans hy.1,hy.2⟩ ha.1

end CLRT.Eigen

