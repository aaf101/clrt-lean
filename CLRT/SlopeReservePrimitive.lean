module
public import CLRT.SlopeReserveVariance
public import CLRT.FavorPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration on the entire residual interval in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeReserve
open FirstOrder
open CalDerivative (density)
open Reserve (K)

variable {n : ℕ} {s u A B m y d a b α t L H c C z : ℝ}


open ProbabilityTheory
open Reserve (ydLaw)

theorem K_cont (n : ℕ) (a r : ℝ) : Continuous (Function.uncurry (Reserve.K n a r)) := by
  have := Favor.transform_cont (0 : Fin (n+2))
  unfold Function.uncurry Reserve.K
  fun_prop

def accept (s A : ℝ) := {p : ℝ × ℝ | p.2 ∈ strip ∧ p.1 ≤ A-s*p.2}

theorem accept_meas (s A : ℝ) : MeasurableSet (accept s A) :=
  (meas_strip.preimage measurable_snd).inter (measurableSet_le measurable_fst (by fun_prop))

def primitive (g : ℝ → ℝ → ℝ) (d x : ℝ) :=
  ∫ y in Iic x, g y d ∂chiSqLaw 1

def acceptance (n : ℕ) (g : ℝ → ℝ → ℝ) (s A : ℝ) :=
  ∫ d in strip, primitive g d (A-s*d) ∂chiSqLaw (n+1)

variable {g : ℝ → ℝ → ℝ}

theorem accept_int (n : ℕ) (hg : Continuous (Function.uncurry g)) (s A : ℝ) :
    Integrable ((accept s A).indicator (Function.uncurry g)) (ydLaw n) := by
  apply (integrable_indicator_iff (accept_meas _ _)).mpr
  have he : accept s A =ᵐ[ydLaw n] accept s A ∩ {p | 0 ≤ p.1} := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := chiSqLaw 1) (ν:=chiSqLaw (n+1))).ae
      (chiSqLaw_nonneg 1)] with p hp
    exact ⟨fun h => ⟨h,hp⟩,And.left⟩
  rw [integrableOn_congr_set_ae he]
  refine (hg.continuousOn.integrableOn_compact
    ((isCompact_Icc (a:=0) (b:=A+2*|s|)).prod compact_strip)).mono_set ?_
  rintro p ⟨⟨hd,hy⟩,hp⟩
  refine ⟨⟨hp,hy.trans ?_⟩,hd⟩
  nlinarith only [neg_le_abs s,mul_le_mul_of_nonneg_right (neg_le_abs s)
    (zero_le_one.trans hd.1),mul_le_mul_of_nonneg_left hd.2 (abs_nonneg s)]

theorem accept_eq (n : ℕ) (hg : Continuous (Function.uncurry g)) (s A : ℝ) :
    IntegrableOn (fun d => primitive g d (A-s*d)) strip (chiSqLaw (n+1)) ∧
    (∫ p, (accept s A).indicator (Function.uncurry g) p ∂ydLaw n) = acceptance n g s A := by
  have hi := accept_int n hg s A
  unfold ydLaw at *
  have he (d : ℝ) : (∫ y, (accept s A).indicator (Function.uncurry g) (y,d) ∂chiSqLaw 1) =
      strip.indicator (fun d => primitive g d (A-s*d)) d := by
    by_cases hd : d ∈ strip
    · rw [indicator_of_mem hd,primitive,← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp [accept,indicator,hd]
    simp [indicator,accept,hd]
  have hi' := hi.integral_prod_right
  simp_rw [he] at hi'
  refine ⟨(integrable_indicator_iff meas_strip).mp hi',?_⟩
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  exact integral_indicator meas_strip

theorem acceptance_one (n : ℕ) (s A : ℝ) :
    acceptance n (fun _ _ => 1) s A = mass n s A := by
  simp [acceptance,primitive,mass,cdf]

private theorem primitive_int (hg : Continuous (Function.uncurry g)) (d x : ℝ) :
    IntegrableOn (fun y => g y d) (Iic x) (chiSqLaw 1) := by
  have he : Iic x =ᵐ[chiSqLaw 1] Icc 0 x := by
    filter_upwards [chiSqLaw_nonneg 1] with y hy
    exact ⟨fun h => ⟨hy,h⟩,And.right⟩
  rw [integrableOn_congr_set_ae he]
  exact (hg.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    isCompact_Icc

private theorem chi_interval (g : ℝ → ℝ) (x y : ℝ) :
    (∫ t in x..y, g t ∂chiSqLaw 1) = ∫ t in x..y, density 0 t * g t := by
  have he (x y : ℝ) :
      (∫ t in Ioc x y, g t ∂chiSqLaw 1) = ∫ t in Ioc x y, density 0 t * g t := by
    change (∫ t in Ioc x y, g t ∂chiSqLaw (0+1)) = _
    rw [←integral_indicator measurableSet_Ioc,Laplace.chi_gamma,gammaMeasure,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (gammaPDF ((((0:ℕ):ℝ)+1)/2) (1/2)) from
          (CalDerivative.density_meas 0).ennreal_ofReal)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg
      (by positivity : 0 < (((0:ℕ):ℝ)+1)/2) (by norm_num : (0:ℝ)<1/2) _),
      smul_eq_mul,indicator,density]
    split <;> simp
  rw [intervalIntegral,intervalIntegral,he,he]

theorem primitive_deriv (hg : Continuous (Function.uncurry g)) (d : ℝ) (hy : 0 < y) :
    HasDerivAt (primitive g d) (density 0 y * g y d) y := by
  have hc : Continuous (fun v => g v d) := hg.comp (continuous_id.prodMk continuous_const)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f:=fun x => density 0 x * g x d) (a:=y))
    ((CalDerivative.density_meas 0).mul hc.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    ((density_cont hy).mul hc.continuousAt)
  apply (hd.const_add (primitive g d y)).congr_of_eventuallyEq
  refine Eventually.of_forall fun x => ?_
  dsimp only [primitive]
  rw [←chi_interval (fun t => g t d),←intervalIntegral.integral_Iic_sub_Iic
    (primitive_int hg d y) (primitive_int hg d x)]
  ring

/-- Appendix `sec:invariant`. The derivative of the weighted rejection
probability is the normalizing constant times the centered conditional
moment, before dividing by the marginal likelihood factor. -/
theorem Calibrated.power_deriv (h : Calibrated n m s A)
    (hg : Continuous (Function.uncurry g)) :
    HasDerivAt (fun u => -acceptance n g u (intercept n m u))
      (normalizer n s A * covariance n s A (fun d => g (A-s*d) d)) s := by
  have hd := path_derivative h.deriv (by rw [h.eq]; exact h : Calibrated n m s (intercept n m s))
    (primitive g) (fun d y => density 0 y*g y d)
    (fun u => (accept_eq n hg _ _).1) (by
      intro l r hl p hp
      exact (((density_cont (hl.trans_le hp.2.1)).comp continuousAt_snd).mul
        (hg.comp continuous_swap).continuousAt).continuousWithinAt)
    (fun d _ y hy => primitive_deriv hg d hy)
  apply hd.neg.congr_deriv
  rw [h.eq,covariance,mul_div_cancel₀ _ h.normalizer_pos.ne',moment,←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun d => by unfold weight; ring

end CLRT.SlopeReserve

