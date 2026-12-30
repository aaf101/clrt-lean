module

public import CLRT.ChartRotation
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Controlling imaginary displacements in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

private theorem components (z : ℂ) :
    (Complex.sin z).im = Real.cos z.re * Real.sinh z.im ∧
    (Complex.cos z).im = - Real.sin z.re * Real.sinh z.im ∧
    (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  have he := Complex.re_add_im z
  have hc : Complex.cos z = Complex.cos z.re * Complex.cosh z.im -
      Complex.sin z.re * (Complex.sinh z.im * Complex.I) := by
    rw [← Complex.cos_mul_I,← Complex.sin_mul_I,← Complex.cos_add,he]
  have hs : Complex.sin z = Complex.sin z.re * Complex.cosh z.im +
      Complex.cos z.re * (Complex.sinh z.im * Complex.I) := by
    rw [← Complex.cos_mul_I,← Complex.sin_mul_I,← Complex.sin_add,he]
  simp [hs,hc,← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]

private theorem spin_step (z : Fin (n+1) → ℂ) :
    colSq (imCol (spin (n+1) z)) = Real.sinh (z 0).im ^ 2 +
      (Real.cos (z 0).re ^ 2 + Real.sinh (z 0).im ^ 2) *
        colSq (imCol (spin n (fun j => z j.succ))) := by
  let u := spin n (fun j => z j.succ)
  obtain ⟨hr,ho⟩ := split_sq (spin_sq (fun j => z j.succ))
  have htail : (fun i : Fin (n+1) => imCol (spin (n+1) z) i.succ) =
      fitColumn (reCol u) (imCol u) (Complex.cos (z 0)).im (Complex.cos (z 0)).re := by
    ext i
    simp only [imCol,spin,Fin.cons_succ,Complex.mul_im,fitColumn,reCol,u]
    ring
  have hep : colSq (imCol (spin (n+1) z)) = (Complex.sin (z 0)).im ^ 2 +
      colSq (fun i : Fin (n+1) => imCol (spin (n+1) z) i.succ) :=
    Fin.sum_univ_succ _
  obtain ⟨hs,hc,hc'⟩ := components (z 0)
  rw [hep,htail,fitColumn_sq,hs,hc,hc']
  unfold u
  rw [hr,ho]
  simp only [mul_pow,neg_sq,Real.cosh_sq]
  linear_combination (Real.sinh (z 0).im ^ 2 * (1 + colSq (imCol (spin n (fun j => z j.succ))))) *
    Real.sin_sq_add_cos_sq (z 0).re

/-- `eq:complex`. On a fixed tube the squared imaginary displacement of the chart
is bounded by a multiple of the sum of squares of the imaginary angles. -/
theorem spin_spread {z : Fin n → ℂ} (hz : ∀ i, |(z i).im| ≤ 1/2) :
    colSq (imCol (spin n z)) ≤ 2^(n+1) * colSq (imCol z) := by
  induction n with
  | zero => simp [spin,colSq,imCol]
  | succ n ih =>
    let z' := fun i : Fin n => z i.succ
    have hc : colSq (imCol z) = (z 0).im ^ 2 + colSq (imCol z') := Fin.sum_univ_succ _
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (small_sinh (hz 0)) 2
    rw [sq_abs,mul_pow,sq_abs] at h₁
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hz 0) 2
    rw [sq_abs] at h₂
    have h₃ : Real.cos (z 0).re ^ 2 + Real.sinh (z 0).im ^ 2 ≤ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (z 0).re,sq_nonneg (Real.sin (z 0).re)]
    rw [spin_step,hc, mul_add]
    apply add_le_add
    · exact h₁.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _))
    · rw [pow_succ' (2:ℝ) (n+1), mul_assoc]
      exact mul_le_mul h₃ (ih (z := z') (fun i => hz i.succ))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)


/-- The complex-linear extension of a real change of orthonormal basis. -/
def liftRotation (H : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin k → ℂ) (i : Fin k) :=
  ∑ j, u j * (rotate H.symm (Pi.single i 1) j : ℂ)

private theorem rot_dot (H : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin k → ℝ) (i : Fin k) :
    colDot u (rotate H.symm (Pi.single i 1)) = rotate H u i := by
  have h : rotate H (rotate H.symm (Pi.single i 1)) = Pi.single i 1 := by
    simp [rotate]
  rw [← rotate_dot H,h]
  simp [colDot,Pi.single_apply]

theorem lift_re (H : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin k → ℂ) :
    reCol (liftRotation H u) = rotate H (reCol u) := by
  ext i
  simp [reCol,liftRotation,Complex.re_sum,← rot_dot H,colDot]

theorem lift_im (H : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin k → ℂ) :
    imCol (liftRotation H u) = rotate H (imCol u) := by
  ext i
  simp [imCol,liftRotation,Complex.im_sum,← rot_dot H,colDot]


def point (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (z : Fin n → ℂ) :=
  liftRotation H (spin n z)

theorem point_entire (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) {z : ℂ → Fin n → ℂ}
    (hz : Differentiable ℂ z) : Differentiable ℂ (fun t => point H (z t)) := by
  refine differentiable_pi.mpr fun i => ?_
  unfold point liftRotation
  apply Differentiable.fun_sum
  intro j _
  exact (differentiable_pi.mp (spin_entire hz) j).mul_const _

theorem spin_cont : Continuous (spin n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ht := ih.comp (show Continuous (fun z : Fin (n+1) → ℂ => fun i : Fin n => z i.succ)
      by fun_prop)
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact Complex.continuous_sin.comp (continuous_apply 0)
    | succ i => exact (Complex.continuous_cos.comp (continuous_apply 0)).mul ((continuous_apply i).comp ht)

theorem point_cont (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) : Continuous (point H) := by
  have hs := spin_cont (n:=n)
  unfold point liftRotation
  fun_prop

theorem rot_sq (H : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin k → ℝ) :
    colSq (rotate H u) = colSq u := by simpa [colSq,colDot,sq] using rotate_dot H u u

theorem point_split (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (z : Fin n → ℂ) :
    colSq (reCol (point H z)) = 1 + colSq (imCol (point H z)) ∧
    colDot (reCol (point H z)) (imCol (point H z)) = 0 := by
  unfold point
  rw [lift_re,lift_im,rot_sq,rot_sq,rotate_dot]
  exact split_sq (spin_sq z)

theorem point_spread (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) {z : Fin n → ℂ}
    (hz : ∀ i, |(z i).im| ≤ 1/2) :
    colSq (imCol (point H z)) ≤ 2^(n+1) * colSq (imCol z) := by
  rw [point,lift_im,rot_sq]
  exact spin_spread hz

end CLRT.Chart
