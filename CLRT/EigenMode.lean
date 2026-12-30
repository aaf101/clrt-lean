module

public import CLRT.EigenKernel
public import CLRT.KummerWronskian
public import CLRT.SpectralSign
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Canonical even solutions of the spatial equation in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

open Kummer

/-- The even solution normalized at the Neumann endpoint, `eq:profile`. -/
def mode (lam x : ℝ) := (M (-lam : ℝ) (↑(x^2/2:ℝ))).re

theorem mode_even (a x : ℝ) : mode a (-x) = mode a x := by simp [mode]

theorem mode_zero (a : ℝ) : mode a 0 = 1 := by simp [mode,M_zero]

private theorem sq_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
  convert ((hasDerivAt_id' x).fun_pow 2).div_const 2 using 1
  norm_num

theorem mode_deriv (a x : ℝ) :
    HasDerivAt (mode a) ((deriv (M (-a : ℝ)) (↑(x^2/2:ℝ))).re * x) x :=
  (entire_x (-a : ℝ) _).hasDerivAt.real_of_complex.comp x (sq_deriv x)

theorem mode_left (a : ℝ) : deriv (mode a) 0 = 0 := by rw [(mode_deriv a 0).deriv,mul_zero]

theorem mode_diff (a : ℝ) : Differentiable ℝ (mode a) :=
  fun x => (mode_deriv a x).differentiableAt

theorem mode_cont (a : ℝ) : Continuous (mode a) := (mode_diff a).continuous


private theorem mode_dderiv (a x : ℝ) :
    HasDerivAt (deriv (mode a)) ((deriv (deriv (M (-a : ℝ))) (↑(x^2/2:ℝ))).re * x * x +
      (deriv (M (-a : ℝ)) (↑(x^2/2:ℝ))).re) x := by
  rw [show deriv (mode a) = _ from funext (fun y => (mode_deriv a y).deriv)]
  have h := ((entire_x (-a : ℝ)).deriv _).hasDerivAt.real_of_complex.comp x (sq_deriv x)
  simpa only [Function.comp_def,mul_one] using h.fun_mul (hasDerivAt_id' x)

/-- The Kummer differential equation yields each normalized even mode of
the Gaussian operator, `eq:profile`. -/
theorem mode_ode (a x : ℝ) :
    deriv (deriv (mode a)) x - x * deriv (mode a) x = -2 * a * mode a x := by
  have h := congrArg Complex.re (ode_M (-a : ℝ) (↑(x^2/2:ℝ)))
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofNat_re,
    Complex.div_ofNat_im,Complex.one_re,Complex.one_im,zero_div] at h
  rw [(mode_dderiv a x).deriv,(mode_deriv a x).deriv,mode]
  linarith only [h]


theorem mode_C2 (a : ℝ) : ContDiff ℝ 2 (mode a) := by
  have hd : Differentiable ℝ (deriv (mode a)) := fun x => (mode_dderiv a x).differentiableAt
  refine contDiff_succ_iff_deriv (n := 1) |>.mpr ⟨mode_diff a,by simp,?_⟩
  refine contDiff_one_iff_deriv.mpr ⟨hd,?_⟩
  rw [show deriv (deriv (mode a)) =
    fun x => -2 * a * mode a x + x * deriv (mode a) x from
      funext fun x => sub_eq_iff_eq_add.mp (mode_ode a x)]
  exact (continuous_const.mul (mode_cont a)).add (continuous_id.mul hd.continuous)

def Root (C a : ℝ) : Prop := 0 < a ∧ mode a C = 0

theorem root_iff : Root C a ↔ 0 < a ∧ M (-a : ℝ) (↑(C^2/2:ℝ)) = 0 := by
  exact and_congr_right fun _ =>
    ⟨fun h => Complex.ext h (real_M _ _),fun h => by rw [mode,h,Complex.zero_re]⟩

theorem principal_exists (hC : 1 < C) : ∃! a, Root C a ∧ a < 1 := by
  obtain ⟨s,⟨hs,hm⟩,hu⟩ := unique_root (C^2/2) (by nlinarith)
  refine ⟨-s,⟨root_iff.mpr ⟨by linarith [hs.2],by rwa [neg_neg]⟩,by linarith [hs.1]⟩,?_⟩
  rintro a ⟨ha,h⟩
  obtain ⟨ha',he⟩ := root_iff.mp ha
  have ht := hu (-a) ⟨⟨by linarith,by linarith⟩,he⟩
  linarith only [ht]


theorem principal_pos (ha : Root C a) (hu : a < 1) (hx : x ∈ Ico 0 C) :
    0 < mode a x := by
  have hh : -a ∈ Ioo (-1:ℝ) 0 := ⟨neg_lt_neg hu,neg_neg_of_pos ha.1⟩
  have ht : StrictAntiOn (mode a) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (mode_cont a).continuousOn
    rw [interior_Ici]
    intro y hy
    rw [(mode_deriv a y).deriv]
    exact mul_neg_of_neg_of_pos (derivative_neg hh (by positivity)) hy
  exact ha.2.symm.trans_lt (ht hx.1 (hx.1.trans hx.2.le) hx.2)

theorem root_gap (hC : 1 < C) (ha : Root C a) (hu : a < 1) :
    ∃ L : ℝ, 1 < L ∧ ∀ b, Root C b → b ≠ a → L ≤ b := by
  have h₁ : mode 1 C ≠ 0 := by
    rw [mode,Complex.ofReal_neg,Complex.ofReal_one,minus_one]
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
    nlinarith
  have ht : Continuous (fun s => mode s C) :=
    Complex.continuous_re.comp ((entire_s _).continuous.comp
      (Complex.continuous_ofReal.comp continuous_neg))
  obtain ⟨L,hL,hl⟩ := exists_Ico_subset_of_mem_nhds
    (show {s | mode s C ≠ 0} ∈ 𝓝 (1:ℝ) from ht.continuousAt (eventually_ne_nhds h₁)) (exists_gt _)
  refine ⟨L,hL,fun b hb hne => ?_⟩
  have hh : 1 ≤ b :=
    le_of_not_gt fun h => hne ((principal_exists hC).unique ⟨hb,h⟩ ⟨ha,hu⟩)
  exact le_of_not_gt fun h => hl ⟨hh,h⟩ hb.2

end CLRT.Eigen

