module

public import CLRT.ComparisonAnalytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Matrix.Normed
import all CLRT.SphericalSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint analyticity of the two-variable average in `eq:compare`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Scale
open Metric

variable {k : ℕ} {A τ M : ℝ} {w c r : ℂ} {x : Alt}


open scoped Matrix.Norms.Operator
open FormalMultilinearSeries

/- Evaluation of the sphere series at the matrix with diagonal y and
off-diagonal entries d, 1 keeps its even part in a square root of d.
All entries are analytic polynomials even at the branch locus. -/
private abbrev PairMat := Matrix (Fin 2) (Fin 2) ℂ


private def pairMat (y d : ℂ) : PairMat :=
  y • (1 : PairMat) + d • Matrix.single 0 1 (1:ℂ) + Matrix.single 1 0 1


private theorem pairMat_power (y d : ℂ) (hr : r^2 = d) (j : ℕ) :
    (pairMat y d ^ j) 0 0 + r * (pairMat y d ^ j) 1 0 = (y+r)^j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ (y+r), ← ih]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    suffices ∀ M : PairMat, ((pairMat y d) 0 0 * M 0 0 + (pairMat y d) 0 1 * M 1 0) +
        r * ((pairMat y d) 1 0 * M 0 0 + (pairMat y d) 1 1 * M 1 0) =
        (M 0 0 + r*M 1 0) * (y+r) from this _
    intro M
    simp [pairMat, ← hr]
    ring


private theorem pairMat_even (y d : ℂ) (hr : r^2 = d) (j : ℕ) :
    (pairMat y d ^ j) 0 0 = ((y+r)^j + (y-r)^j)/2 := by
  rw [sub_eq_add_neg, ← pairMat_power y d hr,
    ← pairMat_power y d ((neg_sq r).trans hr)]
  ring


private def sphereMat (k : ℕ) :=
  ofScalars PairMat (fun j : ℕ => (sphereCoeff k j : ℂ))


private theorem sphereMat_radius (i : Fin k) : (sphereMat k).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun R => le_radius_of_summable _ ?_
  have h := (complex_summable i (↑(R:ℝ))).norm
  apply h.congr
  intro n
  unfold sphereMat
  rw [norm_mul, norm_pow, Complex.norm_real (R:ℝ), Real.norm_of_nonneg R.coe_nonneg]
  exact congrArg (fun v : ℝ => v * (R:ℝ)^n) (ofScalars_norm PairMat (fun j => (sphereCoeff k j : ℂ)) n).symm



private def entry : PairMat →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ (0:Fin 2) (0:Fin 2)).toContinuousLinearMap


private theorem sphereMat_even (i : Fin k) (y d : ℂ) (hr : r^2 = d) :
    entry ((sphereMat k).sum (pairMat y d)) =
    (sphereEntire k (y+r) + sphereEntire k (y-r))/2 := by
  have hrad := sphereMat_radius i
  have h := ((sphereMat k).hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)).hasSum
    (show pairMat y d ∈ eball 0 (sphereMat k).radius by rw [hrad, eball_top]; trivial)
  rw [zero_add] at h
  have hh := (h.mapL entry)
  have hu := ((complex_summable i (y+r)).hasSum.add (complex_summable i (y-r)).hasSum).div_const (2:ℂ)
  refine hh.unique (hu.congr_fun ?_)
  intro j
  change entry ((ofScalars PairMat (fun m => (sphereCoeff k m : ℂ)) j) (fun _ => pairMat y d)) = _
  rw [ofScalars_apply_eq, map_smul]
  change (sphereCoeff k j : ℂ) * ((pairMat y d ^ j) 0 0) = _
  rw [pairMat_even y d hr]
  ring


private theorem sphere_pair_analytic (i : Fin k) {y d r : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (hy : AnalyticAt ℂ y z) (hd : AnalyticAt ℂ d z) (hr : ∀ p, r p ^ 2 = d p) :
    AnalyticAt ℂ (fun p => (sphereEntire k (y p + r p) +
      sphereEntire k (y p - r p))/2) z := by
  have hmat : AnalyticAt ℂ (fun p => pairMat (y p) (d p)) z :=
    ((hy.fun_smul analyticAt_const).fun_add (hd.fun_smul analyticAt_const)).fun_add analyticAt_const
  have hrad := sphereMat_radius i
  have h := ((sphereMat k).hasFPowerSeriesOnBall
    (by rw [hrad]; exact ENNReal.zero_lt_top)).analyticAt_of_mem
      (show pairMat (y z) (d z) ∈ eball 0 (sphereMat k).radius by rw [hrad, eball_top]; trivial)
  simp_rw [← fun p => sphereMat_even i (y p) (d p) (hr p)]
  exact (entry.analyticAt _).comp (h.comp (f:=fun p => pairMat (y p) (d p)) hmat)



private theorem compare_pair (i : Fin k) (A : ℝ) (x : Alt) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => comparison k A z.1 z.2 (Complex.sqrt (z.1*z.2)) x) p := by
  let y (z : ℂ × ℂ) := Yzero A z.1 z.2 x
  let D := 2 * Complex.I * x.a * x.b * A
  let Y (z : ℂ × ℂ) := y z + (x.a:ℂ)^2 * (A:ℂ)^2 * z.1
  let r (z : ℂ × ℂ) := D * Complex.sqrt (z.1*z.2)
  have hs (z : ℂ × ℂ) : (r z)^2 = D^2 * (z.1*z.2) := by
    dsimp [r]
    rw [mul_pow, Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  have hy : AnalyticAt ℂ y p :=
    (((analyticAt_const.fun_sub analyticAt_fst).fun_mul analyticAt_const).fun_mul
      analyticAt_const).fun_sub (analyticAt_snd.fun_mul analyticAt_const)
  have hY : AnalyticAt ℂ Y p := hy.fun_add (analyticAt_const.fun_mul analyticAt_fst)
  have hp := sphere_pair_analytic i hY
    (analyticAt_const.fun_mul (analyticAt_fst.fun_mul analyticAt_snd)) hs
  have hF : Differentiable ℂ (sphereEntire k) :=
    fun z => (sphereEntire_hasDerivAt i z).differentiableAt
  have he : (fun z : ℂ × ℂ => comparison k A z.1 z.2 (Complex.sqrt (z.1*z.2)) x) =
      fun z => ((sphereEntire k (Y z + r z) + sphereEntire k (Y z - r z))/2 -
      sphereEntire k (y z)) / (x.a:ℂ)^2 := by
    funext z
    simp only [comparison,step,Y,y,r,D]
    congr 5 <;> ring
  rw [he]
  exact (hp.fun_sub ((hF.analyticAt _).comp hy)).div_const

/-- The two-variable function in `eq:compare` is entire even on the axes,
where a chosen square root of the product need not be differentiable. -/

theorem Tavg_entire (i : Fin k) (A : ℝ) (μ : FinitePrior Alt) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => Tavg i A μ z.1 z.2 (Complex.sqrt (z.1*z.2))) p := by
  let g (x : μ.indices) (z : ℂ × ℂ) :=
    (derivativeWeight i A μ x : ℂ) * J i A z.1 z.2 (Complex.sqrt (z.1*z.2)) x
  have h : AnalyticAt ℂ (∑ x : μ.indices, g x) p := by
    apply Finset.analyticAt_sum
    intro x _
    exact analyticAt_const.fun_mul (compare_pair i A x p).div_const
  convert h using 1
  funext z
  rw [Finset.sum_apply]
  rfl

end CLRT.Scale

