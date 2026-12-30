module

public import CLRT.AngularTransformed
public import CLRT.AngularLagIntegral
public import CLRT.AngularLagContinuity
public import CLRT.AngularMomentPower
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation of moving angular moments under the outer integral in `lem:flat`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set CLRT.Kummer
namespace CLRT.Volterra

variable {ω s L c : ℂ} {d v ε W ρ C K U : ℝ} {w : ℕ → ℝ → ℂ}

/-- The outer weight is integrable, so a common summable bound passes
through the integral, even if the weight is singular at ξ = 0. -/
theorem outer_hasSum {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {u : ℕ → ℝ}
    (q : ℝ) (hd : 0 ≤ d) (hω : 0 < ω.re)
    (hf : ∀ j, ContinuousOn (f j) (Icc 0 d)) (hu : Summable u)
    (hb : ∀ j, ∀ ξ ∈ Icc (0:ℝ) d, ‖f j ξ‖ ≤ u j)
    (hg : ∀ ξ ∈ Icc (0:ℝ) d, HasSum (fun j => f j ξ) (g ξ)) :
    HasSum (fun j => outer ω q d (f j)) (outer ω q d g) ∧
      ContinuousOn g (Icc 0 d) := by
  refine ⟨?_,(continuousOn_tsum hf hu hb).congr (fun ξ hξ => (hg ξ hξ).tsum_eq.symm)⟩
  let P (ξ : ℝ) := (Real.exp (-q*ξ/2):ℂ) * (ξ:ℂ)^(ω-1)
  have hp : IntervalIntegrable P volume 0 d := by
    simpa only [mul_one] using
      outer_integrable q hd hω (continuousOn_const (c := (1:ℂ)))
  simp only [outer, intervalIntegral.integral_of_le hd]
  apply hasSum_integral_of_dominated_convergence (fun j ξ => ‖P ξ‖ * u j)
  · exact fun j => (outer_integrable q hd hω (hf j)).1.aestronglyMeasurable
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb j ξ (Ioc_subset_Icc_self hξ)) (norm_nonneg _)
  · exact ae_of_all _ fun _ => hu.mul_left _
  · simp_rw [tsum_mul_left]
    exact hp.1.norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    exact (hg ξ (Ioc_subset_Icc_self hξ)).mul_left _

/-- `lem:flat`. The series in the moving density coefficients converges
to the transformed angular integral, also after integration in ξ. -/
theorem outer_transformed (q : ℝ) (hd : d ∈ Ioo (0:ℝ) 1) (hω : 0 < ω.re)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1)
    (hs : ‖s+1/2‖ ≤ 1) (hs₀ : -1 < s.re) (hs₁ : s.re < 0) (hL : d < L.re)
    (hw : ∀ m, ContinuousOn (w m) (Icc 0 d))
    (hw' : ∀ m, ∀ ξ ∈ Icc (0:ℝ) d, ‖w m ξ‖ ≤ W*Real.exp (ε*m))
    (hρ : ρ ∈ Ioo (0:ℝ) 1) (hK : 0 ≤ K)
    (hB : ∀ j, ∀ ξ ∈ Icc (0:ℝ) d, ‖B s (L-ξ) c (fun m => w m ξ) j‖*(v*(L.re-ξ))^j ≤ C*ρ^j)
    (hm : ∀ j, ∀ ξ ∈ Icc (0:ℝ) d, ‖moment s (v*(L.re-ξ)) U j‖ ≤ K*(v*(L.re-ξ))^j) :
    HasSum (fun j => outer ω q d (fun ξ =>
      B s (L-ξ) c (fun m => w m ξ) j * moment s (v*(L.re-ξ)) U j))
      (outer ω q d (fun ξ => transformed s (L-ξ) c (fun m => w m ξ) v U)) ∧
      ContinuousOn (fun ξ : ℝ => transformed s (L-ξ) c (fun m => w m ξ) v U) (Icc 0 d) := by
  have hp (ξ : ℝ) (hξ : ξ ∈ Icc 0 d) : 0 < L.re - ξ :=
    sub_pos.mpr (hξ.2.trans_lt hL)
  refine outer_hasSum q hd.1.le hω ?_
    ((summable_geometric_of_lt_one hρ.1.le hρ.2).mul_left (K*C)) ?_ ?_
  · intro j
    refine (B_continuous hL hw j).mul ((moment_continuous hs₀ hs₁ U j).comp
      (f := fun ξ : ℝ => v*(L.re-ξ)) (by fun_prop) ?_)
    exact fun ξ hξ => mul_pos hv (hp ξ hξ)
  · intro j ξ hξ
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hm j ξ hξ) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc K C]
    exact mul_le_mul_of_nonneg_left (hB j ξ hξ) hK
  · intro ξ hξ
    have hl : 0 < (L-ξ).re := by rw [Complex.sub_re,Complex.ofReal_re]; exact hp ξ hξ
    simpa only [transformed,Complex.sub_re,Complex.ofReal_re] using
      density_moment_hasSum hv he hs hl c (fun m => hw' m ξ hξ) hs₀ U

end CLRT.Volterra
