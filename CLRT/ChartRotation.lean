module

public import CLRT.DirectionUpperPairedStrip
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Successive complex rotations in the proof of `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

/-- The coordinate chart in `sec:fisher`, prior to rotating its pole to a chosen direction.
The last coordinate is the pole and the successive angles turn toward the other axes. -/
def spin : (n : ℕ) → (Fin n → ℂ) → Fin (n+1) → ℂ
  | 0, _ => fun _ => 1
  | n+1, z => Fin.cons (Complex.sin (z 0))
    (fun i => Complex.cos (z 0) * spin n (fun j => z j.succ) i)

def reCol (u : Fin k → ℂ) := fun i => (u i).re
def imCol (u : Fin k → ℂ) := fun i => (u i).im

theorem spin_sq (z : Fin n → ℂ) : ∑ i, spin n z i ^ 2 = 1 := by
  induction n with
  | zero => simp [spin]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [spin, Fin.cons_zero, Fin.cons_succ, mul_pow]
    rw [← Finset.mul_sum,ih,mul_one,Complex.sin_sq_add_cos_sq]

theorem split_sq {u : Fin k → ℂ} (hu : ∑ i, u i ^ 2 = 1) :
    colSq (reCol u) = 1 + colSq (imCol u) ∧ colDot (reCol u) (imCol u) = 0 := by
  have hr := congrArg Complex.re hu
  have hi := congrArg Complex.im hu
  simp only [Complex.re_sum,Complex.im_sum,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_comm (_ : ℂ).im (_ : ℂ).re] at hr hi
  simp only [colSq,colDot,reCol,imCol,pow_two]
  constructor <;> linarith

theorem spin_entire {z : ℂ → Fin n → ℂ} (hz : Differentiable ℂ z) :
    Differentiable ℂ (fun t => spin n (z t)) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have ht := ih (z := fun t i => z t i.succ)
      (differentiable_pi.mpr fun i => differentiable_pi.mp hz _)
    refine differentiable_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact (differentiable_pi.mp hz 0).csin
    | succ i => exact (differentiable_pi.mp hz 0).ccos.mul (differentiable_pi.mp ht i)

end CLRT.Chart
