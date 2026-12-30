module

public import CLRT.PlugShift
public import CLRT.PlugFlagDefs
public import CLRT.FavorPrimitive
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

variable {N : ℕ} {d c t w γ : ℝ} {P : Pair N}

theorem sphere_strict (j : Fin k) : StrictMonoOn (sphereF j) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (Favor.transform_cont j).continuousOn
  rw [interior_Ici]
  exact fun _ hx => sphereF_deriv_pos j hx

theorem sphere_convex (j : Fin k) : ConvexOn ℝ (Ici 0) (sphereF j) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _) (Favor.transform_cont j).continuousOn
  · rw [interior_Ici]
    exact fun _ hx => (sphereF_hasDerivAt j 0 hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(sphereF_hasDerivAt j 0 hx).deriv,(sphereF_hasDerivAt j 0 hy).deriv]
    exact div_le_div_of_nonneg_right (sphereF_monotone _ hxy) (by positivity)

def noisyF (P : Pair N) (d : ℝ) (j : Fin k) (w t : ℝ) :=
  ∫ E, sphereF j (w * (P.lin t + E.1)) ∂noise d

theorem noisyF_measurable (P : Pair N) (d : ℝ) (j : Fin k) :
    Measurable (Function.uncurry (noisyF P d j)) := by
  have h : Measurable (fun p : (ℝ × ℝ) × Mat => sphereF j (p.1.1 * (P.lin p.1.2+p.2.1))) := by
    have := sphereF_measurable j
    unfold Pair.lin; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem noisyF_cont (P : Pair N) (d : ℝ) (j : Fin k) (w : ℝ) :
    Continuous (noisyF P d j w) := by
  have h := Favor.transform_cont j
  exact continuous_parametric_integral_of_continuous
    (f:=fun t (E : Mat) => sphereF j (w * (P.lin t + E.1)))
    (by unfold Function.uncurry Pair.lin; fun_prop) (ball_compact d)

theorem noisyF_int (P : Pair N) (d : ℝ) (j : Fin k) (w t : ℝ) :
    Integrable (fun E => sphereF j (w * (P.lin t + E.1))) (noise d) := by
  have h := Favor.transform_cont j
  exact ContinuousOn.integrableOn_compact (ball_compact d)
    (show Continuous (fun E : Mat => sphereF j (w * (P.lin t + E.1))) by fun_prop).continuousOn

private theorem lin_noise_pos (hd : 0 < d) (hl : d < P.low) (hw : 0 < w)
    (ht : t ∈ Icc (0:ℝ) 1) (E : Mat) (he : E ∈ ball d) :
    0 < w * (P.lin t + E.1) := by
  have h := norm_ball hd.le he
  rw [Prod.norm_def,Real.norm_eq_abs] at h
  have hl' := (abs_le.mp ((le_max_left _ _).trans h)).1
  exact mul_pos hw (by linarith only [hl,hl',(P.lin_mem ht).1])

theorem noisyF_strict (hd : 0 < d) (hl : d < P.low) (j : Fin k) (hw : 0 < w) :
    StrictMonoOn (noisyF P d j w) (Icc 0 1) := by
  intro x hx y hy hxy
  let f := fun s (E : Mat) => sphereF j (w * (P.lin s + E.1))
  have hg (E : Mat) (he : E ∈ ball d) : 0 < f y E - f x E := by
    apply sub_pos.mpr
    apply sphere_strict j (lin_noise_pos hd hl hw hx E he).le (lin_noise_pos hd hl hw hy E he).le
    exact mul_lt_mul_of_pos_left (add_lt_add_left
      (add_lt_add_right (mul_lt_mul_of_pos_left hxy (sub_pos.mpr P.gap)) _) _) hw
  have hi : ∀ s, Integrable (f s) (noise d) := noisyF_int P d j w
  have hh : 0 ≤ᵐ[noise d] (fun E => f y E - f x E) := (noise_mem d).mono fun E h => (hg E h).le
  have hs : 0 < ∫ E, f y E - f x E ∂noise d := by
    apply (integral_pos_iff_support_of_nonneg_ae hh ((hi y).sub (hi x))).mpr
    have hn := Measure.measure_univ_pos.mpr (noise_ne hd)
    rw [noise,Measure.restrict_apply_univ] at hn
    refine lt_of_lt_of_le ?_ (measure_mono (show ball d ⊆ Function.support (fun E => f y E - f x E)
      from fun E h => (hg E h).ne'))
    rw [noise,Measure.restrict_apply (ball_closed d).measurableSet,inter_self]
    exact hn
  rw [integral_sub (hi y) (hi x)] at hs
  exact sub_pos.mp hs

theorem noisyF_convex (hd : 0 < d) (hl : d < P.low) (j : Fin k) (hw : 0 < w) :
    ConvexOn ℝ (Icc 0 1) (noisyF P d j w) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hi := noisyF_int P d j w
  simp only [smul_eq_mul,noisyF]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
  refine integral_mono_ae (hi _) (((hi x).const_mul a).add ((hi y).const_mul b)) ?_
  filter_upwards [noise_mem d] with E he
  have h := (sphere_convex j).2 (lin_noise_pos hd hl hw hx E he).le
    (lin_noise_pos hd hl hw hy E he).le ha hb hab
  simp only [smul_eq_mul] at h
  have heq : w * (P.lin (a*x+b*y)+E.1) =
      a*(w*(P.lin x+E.1))+b*(w*(P.lin y+E.1)) := by
    unfold Pair.lin
    linarith only [congrArg (fun t => t * (w*(P.low+E.1))) hab]
  rw [heq]
  exact h

theorem noisyF_zero (P : Pair N) (d : ℝ) (j : Fin k) (s : ℝ) :
    noisyF P d j 0 s = noisyF P d j 0 0 := by simp [noisyF]

end CLRT.Plug
