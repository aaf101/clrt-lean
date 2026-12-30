module

public import CLRT.DirectionUpperComplex
public import CLRT.DirectionDeficit
public import CLRT.FisherGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of Gaussian reference measure along a complex
great circle in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper FirstOrder

variable {k : ℕ} {v w : Fin k → ℝ}

private def tiltedT (m : Fin k → ℝ) (p : Columns k) :=
  Real.exp (colDot m p.2 - colSq m/2)

private theorem density (m : Fin k → ℝ) :
    columnsLaw 0 m = (columnsLaw 0 0).withDensity (fun p => ENNReal.ofReal (tiltedT m p)) := by
  have hi : Integrable (tiltedT m) (columnsLaw 0 0) := by
    unfold tiltedT
    simpa [Real.exp_sub,expPair,colDot] using
      (pair_integrable (0 : Fin k → ℝ) m).div_const (Real.exp (colSq m/2))
  ext A hA
  let ψ : Test (Columns k) := ⟨A.indicator 1,measurable_one.indicator hA,
    fun x => by by_cases hx : x ∈ A <;> simp [indicator,hx]⟩
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ← integral_indicator hA,
    ← ENNReal.ofReal_toReal (measure_ne_top (columnsLaw 0 m) A)]
  congr 1
  change (columnsLaw 0 m).real A = _
  rw [← integral_indicator_one hA]
  change (∫ p, ψ.reject p ∂columnsLaw 0 m) = _
  rw [pair_tilt,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ A
  · simp [ψ,indicator,hp,expPair,colDot,colSq,tiltedT,← Real.exp_add,sub_eq_add_neg,add_comm]
  · simp [ψ,indicator,hp]


private theorem shifted (m : Fin k → ℝ) (f : Columns k → ℂ) :
    (∫ p, f p ∂columnsLaw 0 m) = ∫ p, (tiltedT m p:ℂ) * f p ∂columnsLaw 0 0 := by
  rw [density,integral_withDensity_eq_integral_toReal_smul
    (by unfold tiltedT colDot; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun p => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ tiltedT m p from (Real.exp_pos _).le),Complex.real_smul])


private theorem line_sq (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0)
    (a : ℝ) (z : ℂ) : ∑ j, line v w a z j ^ 2 = (a:ℂ)^2 := by
  calc
    _ = (a:ℂ)^2 * (Complex.cos z ^ 2 * (colSq v : ℂ) +
          Complex.sin z ^ 2 * (colSq w : ℂ) +
          2 * Complex.cos z * Complex.sin z * (colDot v w : ℂ)) := by
      unfold colSq colDot
      push_cast
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold line; ring
    _ = _ := by simp [hv,hw,ho,Complex.cos_sq_add_sin_sq]


def lin (v w : Fin k → ℝ) (a y : ℝ) (S : Fin k → ℝ) :=
  ((a * Real.cosh y * colDot v S:ℝ):ℂ) + ((a * Real.sinh y * colDot w S:ℝ):ℂ) * Complex.I

private theorem column (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0)
    (a : ℝ) (z : ℂ) (S : Fin k → ℝ) :
    columnLog (line v w a z) S =
      lin (path v w z.re) (perp v w z.re) a z.im S - ((a^2/2:ℝ):ℂ) := by
  rw [columnLog,line_sq hv hw ho,lin]
  unfold colDot
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [line_split]; push_cast; ring


def phaseLog (w : Fin k → ℝ) (b y : ℝ) (T : Fin k → ℝ) :=
  (((b * Real.sinh y)^2 / 2:ℝ):ℂ) + ((b * Real.sinh y * colDot w T:ℝ):ℂ) * Complex.I

private theorem columnT (hv : colSq v = 1) (hw : colSq w = 1) (ho : colDot v w = 0)
    (b : ℝ) (z : ℂ) (T : Fin k → ℝ) :
    let m := (b * Real.cosh z.im) • path v w z.re
    columnLog (line v w b z) T =
      ((colDot m T - colSq m/2:ℝ):ℂ) + phaseLog (perp v w z.re) b z.im T := by
  have he (s : ℝ) (u : Fin k → ℝ) :
      colDot (s • u) T = s * colDot u T := by simp [colDot, Finset.mul_sum,mul_assoc]
  have hh : (b*Real.cosh z.im)^2 = b^2 + (b*Real.sinh z.im)^2 := by
    rw [mul_pow,mul_pow]
    linarith only [congrArg (fun x => b^2*x) (Real.cosh_sq_sub_sinh_sq z.im)]
  dsimp only
  rw [column hv hw ho,lin,phaseLog,he,colSq_smul,path_unit hv hw ho,hh]
  push_cast
  ring


def prefactor (ψ φ : Test (Columns k)) (w : Fin k → ℝ) (a b y : ℝ) (p : Columns k) :=
  ((ψ.reject p - φ.reject p:ℝ):ℂ) * Complex.exp (phaseLog w b y p.2) *
    (Real.exp (-(a^2)/2):ℂ)

def signed (ψ φ : Test (Columns k)) (v w : Fin k → ℝ) (a b y : ℝ) (p : Columns k) :=
  prefactor ψ φ w a b y p * Complex.exp (lin v w a y p.1)

/-- `eq:complex`. Change the reference mean of the second column to the
real part of the continued mean on the complex great circle. -/
theorem shift_gain (ψ φ : Test (Columns k)) (hv : colSq v = 1) (hw : colSq w = 1)
    (ho : colDot v w = 0) (a b : ℝ) (z : ℂ) :
    analyticGain ψ φ a b v w z =
      ∫ p, signed ψ φ (path v w z.re) (perp v w z.re) a b z.im p
        ∂columnsLaw 0 ((b * Real.cosh z.im) • path v w z.re) := by
  rw [analyticGain, complexGain, shifted ((b * Real.cosh z.im) • path v w z.re)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [gainKernel,signed,prefactor,tiltedT]
  rw [column hv hw ho,columnT hv hw ho,Complex.ofReal_exp,Complex.ofReal_exp]
  rw [sub_eq_add_neg (lin _ _ _ _ _),← Complex.ofReal_neg,neg_div]
  simp only [Complex.exp_add]
  ring

end CLRT.DirectionUpper
