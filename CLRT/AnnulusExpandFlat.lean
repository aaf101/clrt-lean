module

public import CLRT.AnnulusExpandLeading
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}


variable {z r t d α : ℝ} {b : ℕ → ℝ} {J : ℕ}

open WithLp
variable {m : ℕ} {K : ℝ}

theorem radius_sub (p : Point) (hp : 0 < x p) (z : Noise n) :
    |radius p (u p • z)-x p| ≤ |u p| * √((n:ℝ)+2) * (1+‖z‖) := by
  let w : Noise n := Pi.single 0 (x p)
  have hw : ‖(toLp 2 w : Vec (n+2))‖ = x p := by
    rw [← sqrt_sq (norm_nonneg (toLp 2 w : Vec (n+2))),norm_sq_col]
    simp [w,colSq,Pi.single_apply,ite_pow,sqrt_sq hp.le]
  have hz : ‖(toLp 2 z : Vec (n+2))‖ ≤ √((n:ℝ)+2)*‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sq_col,mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin (n+2), ‖z‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs,sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = _ := by simp
  have he : radius p (u p • z) =
      ‖(toLp 2 w : Vec (n+2)) + u p • (toLp 2 z : Vec (n+2))‖ := by
    rw [radius,← norm_sq_col,sqrt_sq (norm_nonneg _)]
    rfl
  have hh := abs_norm_sub_norm_le (toLp 2 w+u p • (toLp 2 z : Vec (n+2))) (toLp 2 w)
  rw [← he,hw,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hh
  apply hh.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz.trans (by gcongr; linarith)) (abs_nonneg _)

theorem kernel_majorant {p : Point} (hc : 0 < c) (hp : p ∈ strip c)
    (a : ℝ) (hf : Supported f) (z : Noise n) :
    |kernel a f p z| ≤ (exp (-(a^2)/2) * cosh (a*√(2*c))) *
      |f (radius p (u p • z))| * exp (cost a*(1+‖z‖)) := by
  have hx := compact_wide hc (strip_compact c hp)
  by_cases hy : f (radius p (u p • z)) = 0
  · simp [kernel,base,hy]
  have hr : 1/2 ≤ radius p (u p • z) := (hf.2 hy).1
  have hr' : 0 < radius p (u p • z) := (by norm_num : (0:ℝ)<1/2).trans_le hr
  have he : |x p + (u p • z) 0| ≤ radius p (u p • z) := by
    simpa [shifted,radius] using
      (norm_le_pi_norm (shifted p (u p • z)) 0).trans (sup_norm_le_sqrt _)
  have hb : boundary p ≤ 2*c := by
    have hg : 0 < trial p := hx.2.2.2
    apply le_trans _ hp.2.2.2.2.le
    exact mul_le_of_le_one_right hg.le (sub_le_self 1 (by positivity))
  rw [kernel,abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [base,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (cosh_pos _),
      mul_right_comm (exp _) |f _|]
    gcongr
    rw [cosh_le_cosh,abs_div,abs_mul,abs_of_pos hr',div_le_iff₀ hr']
    apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
    gcongr
  have hh : |phase a p (u p • z) (z 1/(1+‖z‖))| < cost a :=
    phase_bound (embed_region z hx) hr a
  have hv : |a*h p*x p*z 1/radius p (u p • z)| ≤ cost a*(1+‖z‖) := by
    have ht : 0 < 1+‖z‖ := by positivity
    rw [show a*h p*x p*z 1/radius p (u p • z) =
      phase a p (u p • z) (z 1/(1+‖z‖))*(1+‖z‖) by unfold phase; field_simp,
      abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hh.le ht.le
  rw [abs_of_pos (cosh_pos _),cosh_eq]
  linarith only [exp_le_exp.mpr (abs_le.mp hv).2,exp_le_exp.mpr (neg_le.mpr (abs_le.mp hv).1)]


theorem mix_growth (n : ℕ) (hc : 0 < c) (a : ℝ) (hf : Supported f)
    (hK : 0 < K) (h : ∀ y : ℝ, |f y| ≤ K * |y-r|^m) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ strip c, x p = r → |mix n a f p| ≤ L * |u p|^m := by
  let F : Noise n → ℝ := fun z => exp (cost a*(1+‖z‖)) * (1+‖z‖)^m
  let C := exp (-(a^2)/2) * cosh (a*√(2*c))
  let D := C*K*(√((n:ℝ)+2))^m
  have hC : 0 ≤ C := mul_nonneg (exp_pos _).le (cosh_pos _).le
  have hD : 0 ≤ D := by unfold D; positivity
  have hF : Integrable F (gaussian 0) := exp_envelope (n+2) (cost a) m
  refine ⟨|D*(∫ z, F z ∂gaussian 0)|+1,by positivity,?_⟩
  intro p hp he
  have hx : 0 < x p := (by norm_num : (0:ℝ)<1/3).trans hp.1.1
  have ht : |mix n a f p| ≤ ∫ z, D * |u p|^m * F z ∂gaussian 0 := by
    rw [← Real.norm_eq_abs,mix]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (mix_integrable n a hf p).norm (hF.const_mul _)
    intro z
    dsimp only
    rw [Real.norm_eq_abs]
    apply (kernel_majorant hc hp a hf z).trans
    have hr : |f (radius p (u p • z))| ≤ K *
        (|u p| * √((n:ℝ)+2) * (1+‖z‖))^m :=
      (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (he ▸ radius_sub p hx z) _) hK.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC)
      (exp_pos _).le).trans_eq (by unfold F D C; rw [mul_pow,mul_pow];ring)
  rw [integral_const_mul,mul_right_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

end Expansion

end CLRT.Annulus

