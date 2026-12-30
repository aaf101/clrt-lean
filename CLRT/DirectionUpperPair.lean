module

public import CLRT.DirectionUpperShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional centering and paired likelihoods in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper FirstOrder

variable {k : ℕ} {v w : Fin k → ℝ}

theorem norm_prefactor (ψ φ : Test (Columns k)) (w : Fin k → ℝ) (a b y : ℝ) (p : Columns k) :
    ‖prefactor ψ φ w a b y p‖ =
      |ψ.reject p - φ.reject p| * Real.exp ((b * Real.sinh y)^2 / 2) *
       Real.exp (-(a^2)/2) := by
  simp only [prefactor,phaseLog,norm_mul,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]


private theorem pre_bound (ψ φ : Test (Columns k)) (w : Fin k → ℝ) (a b y : ℝ) (p : Columns k) :
    ‖prefactor ψ φ w a b y p‖ ≤ Real.exp ((b * Real.sinh y)^2 / 2) * Real.exp (-(a^2)/2) := by
  rw [norm_prefactor]
  obtain ⟨h₁,h₂⟩ := ψ.bounds p
  obtain ⟨h₃,h₄⟩ := φ.bounds p
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_le.mpr ⟨by linarith,by linarith⟩)) (Real.exp_pos _).le


private theorem signed_int (ψ φ : Test (Columns k)) (v w m : Fin k → ℝ) (a b y : ℝ) :
    Integrable (signed ψ φ v w a b y) (columnsLaw 0 m) := by
  have hm : Measurable (signed ψ φ v w a b y) := by
    have hψ := ψ.measurable
    have hφ := φ.measurable
    unfold signed prefactor lin phaseLog colDot
    fun_prop
  refine ((Oracle.integrable_exp v m (a*Real.cosh y)).const_mul
    (Real.exp ((b * Real.sinh y)^2 / 2) * Real.exp (-(a^2)/2))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [signed,norm_mul,Complex.norm_exp,lin,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (pre_bound ψ φ w a b y p) (Real.exp_pos _).le


private theorem centered {α : ℝ} {ψ φ : Test (Columns k)} (hψ : CondSimilar α ψ)
    (hφ : CondSimilar α φ) (w m : Fin k → ℝ) (a b y : ℝ) :
    Integrable (prefactor ψ φ w a b y) (columnsLaw 0 m) ∧
    (∫ p, prefactor ψ φ w a b y p ∂columnsLaw 0 m) = 0 := by
  have hm : Measurable (prefactor ψ φ w a b y) := by
    have h₁ := ψ.measurable
    have h₂ := φ.measurable
    unfold prefactor phaseLog colDot
    fun_prop
  have hi : Integrable (prefactor ψ φ w a b y) (columnsLaw 0 m) :=
    (integrable_const (Real.exp ((b * Real.sinh y)^2 / 2) * Real.exp (-(a^2)/2))).mono'
      hm.aestronglyMeasurable (ae_of_all _ (pre_bound ψ φ w a b y))
  refine ⟨hi,?_⟩
  rw [columnsLaw,integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hψ m,hφ m] with T ht hu
  have hi' (χ : Test (Columns k)) :
      Integrable (fun S => χ.reject (S,T)) (Conditional.gaussian 0) :=
    (integrable_const (1:ℝ)).mono'
      (χ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun S => by
        rw [Real.norm_eq_abs,abs_of_nonneg (χ.bounds _).1]
        exact (χ.bounds _).2)
  dsimp only [prefactor,Pi.zero_apply]
  unfold conditionalRejection at ht hu
  rw [integral_mul_const,integral_mul_const,integral_complex_ofReal,
    integral_sub (hi' ψ) (hi' φ),ht,hu,sub_self]
  simp


def centeredKernel (ψ φ : Test (Columns k)) (v w : Fin k → ℝ) (a b y c : ℝ)
    (p : Columns k) :=
  prefactor ψ φ w a b y p *
    (Complex.cosh (lin v w a y p.1) - (Real.cosh (a*Real.cosh y*c):ℂ))

/-- `eq:complex`. Conditional similarity permits centering at the
limiting critical value for every complex argument. -/
theorem paired_gain {α : ℝ} {ψ φ : Test (Columns k)} (hψ : CondSimilar α ψ)
    (hφ : CondSimilar α φ) (hv : colSq v = 1) (hw : colSq w = 1)
    (ho : colDot v w = 0) (a b c : ℝ) (z : ℂ) :
    (analyticGain ψ φ a b v w z + analyticGain ψ φ (-a) b v w z)/2 =
      ∫ p, centeredKernel ψ φ (path v w z.re) (perp v w z.re) a b z.im c p
        ∂columnsLaw 0 ((b * Real.cosh z.im) • path v w z.re) := by
  let m := (b * Real.cosh z.im) • path v w z.re
  let W := perp v w z.re
  let V := path v w z.re
  let C := (Real.cosh (a*Real.cosh z.im*c):ℂ)
  obtain ⟨hpre,hzero⟩ := centered hψ hφ W m a b z.im
  rw [shift_gain ψ φ hv hw ho,shift_gain ψ φ hv hw ho]
  have hi := signed_int ψ φ V W m a b z.im
  have hj := signed_int ψ φ V W m (-a) b z.im
  rw [← integral_add hi hj,← integral_div]
  calc
    _ = ∫ p, (signed ψ φ V W a b z.im p + signed ψ φ V W (-a) b z.im p)/2 -
        prefactor ψ φ W a b z.im p * C ∂columnsLaw 0 m := by
      have hd : Integrable (fun p =>
          (signed ψ φ V W a b z.im p + signed ψ φ V W (-a) b z.im p)/2) (columnsLaw 0 m) := (hi.add hj).div_const _
      rw [integral_sub hd (hpre.mul_const C),integral_mul_const,hzero,
        zero_mul,sub_zero]
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have hlin : lin V W (-a) z.im p.1 = - lin V W a z.im p.1 := by unfold lin; push_cast; ring
      have hp : prefactor ψ φ W (-a) b z.im p = prefactor ψ φ W a b z.im p := by
        rw [prefactor,prefactor,neg_sq]
      dsimp only [signed,centeredKernel]
      rw [hp,hlin,Complex.cosh]
      unfold C V W
      ring

end CLRT.DirectionUpper
