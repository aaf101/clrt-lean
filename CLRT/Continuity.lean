module

public import CLRT.Known

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace CLRT

open Conditional (gaussian)
variable {k : ℕ}

private def bound (m s : Fin k → ℝ) : ℝ :=
  ∏ i, (Real.exp ((|m i| + 1) * s i) + Real.exp (- (|m i| + 1) * s i))

private theorem integrable_bound (m : Fin k → ℝ) : Integrable (bound m) (gaussian 0) := by
  exact Integrable.fintype_prod (μ := fun _ : Fin k => gaussianReal 0 1)
    (f := fun i x => Real.exp ((|m i| + 1) * x) + Real.exp (-(|m i| + 1) * x))
    (fun i => (integrable_exp_mul_gaussianReal _).add (integrable_exp_mul_gaussianReal _))

private theorem scalar_bound (x d y : ℝ) (h : |x| < d) :
    Real.exp (x * y) ≤ Real.exp (d * y) + Real.exp (-d * y) := by
  rcases le_total 0 y with hy|hy
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self x |>.trans h.le) hy)
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (abs_lt.mp h).1.le hy)

private theorem bound_dot {x m : Fin k → ℝ} (h : ∀ i, |x i| < |m i| + 1) (s : Fin k → ℝ) :
    Real.exp (colDot x s) ≤ bound m s := by
  rw [colDot, Real.exp_sum]
  unfold bound
  generalize (Finset.univ : Finset (Fin k)) = I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (scalar_bound _ _ _ (h i)) ih
      (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Section 2.1. Continuity for every measurable randomized rule, with
no continuity assumption on the rule or on its rejection boundary. -/
theorem continuous_power (ψ : Test (Columns k)) :
    Continuous (fun m : Columns k => ∫ p, ψ.reject p ∂columnsLaw m.1 m.2) := by
  simp_rw [pair_tilt]
  apply Continuous.mul
  · unfold colSq
    fun_prop
  rw [continuous_iff_continuousAt]
  intro m
  refine continuousAt_of_dominated ?_ ?_ ((integrable_bound m.1).mul_prod (integrable_bound m.2)) ?_
  · refine Eventually.of_forall fun x => ?_
    exact (ψ.mul_integrable (pair_integrable x.1 x.2)).aestronglyMeasurable
  · have ha : ∀ᶠ x : Columns k in 𝓝 m, ∀ i, |x.1 i| < |m.1 i| + 1 := by
      apply eventually_all.mpr
      intro i
      exact ((continuous_apply i).comp continuous_fst).abs.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _))
    have hb : ∀ᶠ x : Columns k in 𝓝 m, ∀ i, |x.2 i| < |m.2 i| + 1 := by
      apply eventually_all.mpr
      intro i
      exact ((continuous_apply i).comp continuous_snd).abs.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _))
    filter_upwards [ha, hb] with x hx hy
    refine ae_of_all _ fun p => ?_
    have hp : 0 < expPair x.1 x.2 p := Real.exp_pos _
    rw [Real.norm_of_nonneg (mul_nonneg (ψ.bounds p).1 hp.le)]
    apply le_trans (mul_le_of_le_one_left hp.le (ψ.bounds p).2)
    rw [expPair, Real.exp_add]
    exact mul_le_mul (bound_dot hx _) (bound_dot hy _) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (bound_dot hx _))
  · refine ae_of_all _ fun p => ?_
    unfold expPair colDot
    fun_prop

/-- Section 2.1. For any fixed first stage, power is continuous in β. -/
theorem continuous_structural (C : Coordinates) (ψ : Test (Columns k)) (v : Fin k → ℝ) :
    Continuous (fun β => power (structuralLaw C k) ψ (β, v)) := by
  have hm : Continuous (fun β : ℝ =>
      ((C.r₁ * (β - C.β₀)) • v, (C.r₂ + C.r₃ * (β - C.β₀)) • v)) := by fun_prop
  simpa only [Function.comp_def, power, structuralLaw] using (continuous_power ψ).comp hm

/-- `sec:conditional`. Every weak improvement on a conditionally similar
test is similar. The conclusion here concerns unconditional size. -/
theorem similar_of_weak_improvement (C : Coordinates) {φ ψ : Test (Columns k)} {α : ℝ}
    (hφ : CondSimilar α φ)
    (hw : WeaklyImproves (structuralLaw C k) (fun θ => θ.1 = C.β₀) ψ φ) :
    Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α ψ := by
  obtain ⟨hn, ha⟩ := (weaklyImproves_iff (structuralLaw C k) (fun θ => θ.1 = C.β₀) ψ φ).mp hw
  have hs : Similar (structuralLaw C k) (fun θ => θ.1 = C.β₀) α φ := by
    rintro ⟨β,v⟩ (h : β = C.β₀)
    subst β
    simp only [power, structuralLaw, sub_self, mul_zero, zero_smul, add_zero]
    exact condSimilar_null hφ _
  exact similar_of_continuous (structuralLaw C k) C.β₀ α ψ φ hs (fun θ h => (hn θ h).trans_eq (hs θ h))
    (fun β w h => ha (β,w) h) (fun τ v => (continuous_structural C τ v).continuousAt)

/-- `sec:conditional`. The fixed-t power function is continuous in all
coordinates of the alternative mean. -/
theorem continuous_column (τ : Test (Fin k → ℝ)) :
    Continuous (fun s => ∫ x, τ.reject x ∂gaussian s) := by
  let ψ := τ.lift (Fin k → ℝ)
  have h := (continuous_power ψ).comp
    (show Continuous (fun s : Fin k → ℝ => (s, (0 : Fin k → ℝ))) by fun_prop)
  have he (s : Fin k → ℝ) : (∫ p, ψ.reject p ∂columnsLaw s 0) = ∫ x, τ.reject x ∂gaussian s :=
    power_lift (fun t => gaussian t) (gaussian 0) τ s
  simpa only [Function.comp_def, he] using h

end CLRT
