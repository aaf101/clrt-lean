module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace CLRT.Singularity

/-- `lem:singularity`. Taylor coefficient at a center in the common
domain of the kernels. -/
def coeff (F : ℂ → ℂ) (x : ℂ) (j : ℕ) := iteratedDeriv j F x / (j.factorial : ℂ)

private theorem deriv_real {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x:ℂ))
    (hre : ∀ᶠ y : ℝ in 𝓝 x, (F y).im = 0) : (deriv F x).im = 0 := by
  have hd := hF.differentiableAt.hasDerivAt
  have he : (fun y : ℝ => F y) =ᶠ[𝓝 x] (fun y : ℝ => ((F y).re:ℂ)) := by
    filter_upwards [hre] with y hy
    exact Complex.ext rfl hy
  have h := hd.comp_ofReal.deriv.symm.trans
    (he.deriv_eq.trans hd.real_of_complex.ofReal_comp.deriv)
  exact congrArg Complex.im h

/-- `lem:singularity`. An analytic function real on a real neighborhood
has real Taylor coefficients there. -/
theorem coeff_real {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x:ℂ))
    (hre : ∀ᶠ y : ℝ in 𝓝 x, (F y).im = 0) (j : ℕ) :
    (coeff F x j).im = 0 := by
  have h : (iteratedDeriv j F x).im = 0 := by
    induction j generalizing F with
    | zero => simpa only [iteratedDeriv_zero] using hre.self_of_nhds
    | succ j ih =>
      rw [iteratedDeriv_succ']
      apply ih hF.deriv
      filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually
        hF.eventually_analyticAt, hre.eventually_nhds] with y hy hy'
      exact deriv_real hy hy'
  rw [coeff, ← Complex.ofReal_natCast, Complex.div_ofReal_im, h, zero_div]

/-- `lem:singularity`. The Cauchy bound on a common disk. -/
theorem coeff_bound {h : ℂ → ℂ} {x : ℂ} {r M : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (closedBall x r))
    (hm : ∀ z ∈ closedBall x r, ‖h z‖ ≤ M) (j : ℕ) :
    ‖coeff h x j‖ ≤ M / r^j := by
  have hd : DiffContOnCl ℂ h (ball x r) :=
    (hh.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hd
    (fun z hz => hm z (sphere_subset_closedBall hz))
  rw [coeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

private theorem factorial_ratio (j i : ℕ) (hi : i ≤ j) (z w : ℂ) :
    (j.choose i : ℂ) * z * w / (j.factorial : ℂ) =
      (z / (i.factorial : ℂ)) * (w / ((j-i).factorial : ℂ)) := by
  have h : (j.choose i : ℂ) * (i.factorial : ℂ) * ((j-i).factorial : ℂ) = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi' : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  have hj' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
  have hd : ((j-i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (j-i))
  field_simp
  linear_combination z*w*h

/-- `lem:singularity`. Normalized Taylor recurrence for a kernel whose
logarithmic derivative is a scalar multiple of an analytic function. -/
theorem coeff_rec {F h : ℂ → ℂ} {P x : ℂ}
    (hF : AnalyticAt ℂ F x) (hh : AnalyticAt ℂ h x)
    (he : ∀ᶠ z in 𝓝 x, deriv F z = P * (h z * F z)) (j : ℕ) :
    (j+1:ℂ) * coeff F x (j+1) =
      P * ∑ i ∈ Finset.range (j+1), coeff h x i * coeff F x (j-i) := by
  have hd : deriv F =ᶠ[𝓝 x] (fun z => P * (h z * F z)) := he
  have hf : (j+1:ℂ) * coeff F x (j+1) =
      iteratedDeriv j (deriv F) x / (j.factorial:ℂ) := by
    rw [coeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hj : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp
  rw [hf, hd.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (hh.contDiffAt) (hF.contDiffAt), mul_div_assoc, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    factorial_ratio j i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _ _

end CLRT.Singularity
