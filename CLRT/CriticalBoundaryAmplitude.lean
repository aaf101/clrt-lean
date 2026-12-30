module

public import CLRT.CriticalBoundaryDefs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Amplitudes across the threshold in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Metric
open scoped ComplexConjugate
namespace CLRT.Volterra.CriticalBranch

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ} {ν ε d v x : ℝ}

private theorem x_ball (hx : x ∈ Icc (0:ℝ) v) : (x:ℂ) ∈ closedBall (0:ℂ) v := by
  rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hx.1]
  exact hx.2

/-- `eq:ABC`. Joint continuity holds up to both endpoints in each real
variable, on the entire complex neighborhood. -/
theorem A_continuous (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ContinuousOn (fun p : (ℂ × ℝ) × ℝ => A s w p.1.1 p.1.2 p.2)
      ((V ×ˢ Icc (0:ℝ) d) ×ˢ Icc (0:ℝ) v) := by
  obtain ⟨B,hB,hb⟩ := hw.growth
  exact Kummer.amplitude_continuousOn (s := fun p : (ℂ × ℝ) × ℝ => s p.1.1)
    (x := fun p => (p.2:ℂ)) (w := fun p m => w p.1.1 m p.1.2)
    hv he hB.le (fun _ hp => (h.small _ hp.1.1).le)
    (fun _ hp m => hb _ hp.1.1 m _ hp.1.2) (fun _ hp => x_ball hp.2)
    (h.analytic.continuousOn.comp (continuousOn_fst.comp continuousOn_fst
      (mapsTo_univ _ _)) (fun _ hp => hp.1.1))
    (fun m => (hw.weight_joint h.opened m).comp continuousOn_fst (fun _ hp => hp.1))
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn

/-- `eq:ABC`. Holomorphic dependence on the scale for each fixed ξ and x. -/
theorem A_analytic (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hξ : ξ ∈ Icc (0:ℝ) d)
    (hx : x ∈ Icc (0:ℝ) v) : AnalyticOnNhd ℂ (fun z => A s w z ξ x) V := by
  obtain ⟨B,hB,hb⟩ := hw.growth
  exact Kummer.amplitude_analytic_curve (x := fun _ => (x:ℂ))
    (w := fun z m => w z m ξ) h.opened hv he hB.le (fun _ hz => (h.small _ hz).le)
    (fun _ hz m => hb _ hz m _ hξ) (fun _ _ => x_ball hx)
    h.analytic (fun m => hw.analytic m ξ hξ) (fun _ _ => analyticAt_const)

private theorem A_zero_real (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    {t : ℝ} (ht : (t:ℂ) ∈ V) (hx : x < 1) :
    A s w t 0 x = ↑((1-x)^(-(s t).re-1/2) : ℝ) := by
  rw [A_zero hw ht, Complex.ofReal_cpow (sub_nonneg.mpr hx.le)]
  push_cast
  rw [h.real_value ht]

/-- `eq:ABC`. Real weights yield a real angular amplitude on the real
part of the scale neighborhood. -/
theorem A_real (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hξ : ξ ∈ Icc (0:ℝ) d) (hx : x ∈ Icc (0:ℝ) v) : (A s w t ξ x).im = 0 := by
  have hh := A_zero_real h hw ht (hx.2.trans_lt (Kummer.amplitude_radius hv he))
  rw [A_zero hw ht] at hh
  rw [← Complex.conj_eq_iff_im,A,Kummer.amplitude,hh,map_mul,Complex.conj_ofReal,
    Complex.conj_tsum]
  congr 1
  refine tsum_congr fun m => ?_
  rw [map_mul,Complex.conj_eq_iff_im.mpr (hw.real t ht m ξ hξ)]
  simp

/-- `eq:ABC`. The initial amplitude has the explicit positive lower
bound 1−v at every real scale in the given neighborhood. -/
theorem A_zero_lower (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) {t : ℝ} (ht : (t:ℂ) ∈ V)
    (hx : x ∈ Icc (0:ℝ) v) : 1-v ≤ (A s w t 0 x).re := by
  have hx' := hx.2.trans_lt (Kummer.amplitude_radius hv he)
  rw [A_zero_real h hw ht hx',Complex.ofReal_re]
  refine (sub_le_sub_left hx.2 1).trans ?_
  have hs := (h.strip _ ht).1
  exact (Real.rpow_one (1-x)).ge.trans (Real.rpow_le_rpow_of_exponent_ge
    (sub_pos.mpr hx') (sub_le_self _ hx.1) (by linarith))

/-- `eq:ABC`. The amplitude and its first derivative in the real angular
argument admit a common bound uniform in the scale and offset. -/
theorem A_bound (h : CriticalBranch V s) (hw : Solution V F s w 1 d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ V, ∀ ξ ∈ Icc (0:ℝ) d, ∀ x ∈ Icc (0:ℝ) v,
      ‖A s w z ξ x‖ ≤ K ∧ DifferentiableAt ℝ (A s w z ξ) x ∧
        ‖deriv (A s w z ξ) x‖ ≤ K := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨R,hR,hR'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  obtain ⟨B,hB,hb⟩ := hw.growth
  obtain ⟨K,hK,hk⟩ := Kummer.amplitude_bound ε R B (hv.trans hR)
    ((lt_div_iff₀ hp).mp hR') hB.le
  refine ⟨max K (K/(R-v)), hK.trans_le (le_max_left _ _),?_⟩
  intro z hz ξ hξ x hx
  let g := Kummer.amplitude (s z) (fun m => w z m ξ)
  have hg : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R) ∧
      ∀ y ∈ closedBall (0:ℂ) R, ‖g y‖ ≤ K :=
    hk _ _ (h.small z hz).le (fun m => hb z hz m ξ hξ)
  have hm : closedBall (x:ℂ) (R-v) ⊆ closedBall (0:ℂ) R := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right,Complex.norm_of_nonneg hx.1]
    linarith [hx.2]
  have hd : HasDerivAt (A s w z ξ) (deriv g x) x :=
    (hg.1 _ (hm (mem_closedBall_self (sub_nonneg.mpr hR.le)))).differentiableAt.hasDerivAt.comp_ofReal
  refine ⟨(hg.2 _ (hm (mem_closedBall_self (sub_nonneg.mpr hR.le)))).trans (le_max_left _ _),
    hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hR)
    (hg.1.differentiableOn.diffContOnCl_ball hm)
    (fun _ hy => hg.2 _ (hm (sphere_subset_closedBall hy)))).trans (le_max_right _ _)

end CLRT.Volterra.CriticalBranch
