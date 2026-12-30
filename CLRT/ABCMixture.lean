module

public import CLRT.ABCGaussian
public import CLRT.ABCPhaseBounds
public import CLRT.AngularMixtureBoundary
public import CLRT.FirstLimitCritical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the gain against the tilted Gaussian

At one fixed radial lag and angle the signed power difference becomes
a central expectation. Conditional similarity removes the reference
value before integration over the lag and angle.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set CLRT.AngularMixture
namespace CLRT.ABC

variable {k : ℕ} {l v : ℝ}

theorem q_mul_yStat (p : Columns k) : colSq p.2 * yStat p = (colDot p.1 p.2)^2 := by
  unfold yStat
  by_cases he : colSq p.2 = 0
  · simp [(colSq_eq_zero _).mp he,colDot,colSq]
  exact mul_div_cancel₀ _ he

/-- `eq:ABC`. The signed Gaussian average equals the three-statistic kernel,
including when the second column is zero. -/
theorem mixC_J (z : ℂ) (hv : v ∈ Icc (0:ℝ) 1) (p : Columns k) :
    mixC z v p = J z (colSq p.2) (yStat p) (dStat p) v := by
  have hs : v*(1-v)*colSq p.2*yStat p =
      (Real.sqrt v*Real.sqrt (1-v)*colDot p.1 p.2)^2 := by
    rw [mul_assoc _ (colSq p.2),q_mul_yStat,mul_pow,mul_pow,
      Real.sq_sqrt hv.1,Real.sq_sqrt (sub_nonneg.mpr hv.2)]
  have he : z*↑(colSq p.2)/2+z*↑(colSq p.1-colSq p.2)*↑v/2 =
      z*↑(((1-v)*colSq p.2+v*(yStat p+dStat p))/2) := by
    unfold dStat
    push_cast
    ring
  rw [mixC_formula z hv,← Complex.exp_add,he,J,hs,Real.sqrt_sq_eq_abs]
  rcases le_total 0 (Real.sqrt v*Real.sqrt (1-v)*colDot p.1 p.2) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Complex.ofReal_neg,mul_neg,Complex.cosh_neg]

/-- `eq:ABC`. Gaussian integrability of the signed observation kernel. -/
theorem mixture_J_integrable (ψ φ : Test (Columns k))
    (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (fun p => (↑(ψ.reject p-φ.reject p):ℂ) *
      J l (colSq p.2) (yStat p) (dStat p) v) (columnsLaw 0 0) := by
  refine weighted_integrable ψ φ (f := fun q y d => J l q y d v) (H := 1) hl.2 0
    (by unfold J; fun_prop) ?_
  intro q y d hq hy hd
  simpa only [pow_zero,one_mul,Complex.ofReal_re] using
    norm_J_le (l := (l:ℂ)) hl.1.le hq hy hd hv

/-- `eq:ABC`. The joint integrability needed to reverse the Gaussian and
central averages follows by integrating the positive likelihood first. -/
theorem mixture_joint_integrable (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (fun x : (Fin k → ℝ) × Columns k => weight l x.1 * L x.1 v x.2)
      (volume.prod (columnsLaw 0 0)) := by
  have hm : Measurable (fun x : (Fin k → ℝ) × Columns k => weight l x.1 * L x.1 v x.2) := by
    unfold weight L Q colSq colDot
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ (weight_integrable hl.1 v),?_⟩
  simp only [Real.norm_of_nonneg (mul_pos (weight_pos hl.1 _) (L_pos _ _ _)).le,
    weight_integral hl.1]
  refine (exp_cols_integrable hl.2).mono' (by unfold mix fitColumn colSq; fun_prop)
    (ae_of_all _ fun p => ?_)
  have hg : 0 ≤ colSq p.2 := by unfold colSq; positivity
  have h := norm_J_le (l := (l:ℂ)) hl.1.le hg (yStat_nonneg p) (dStat_nonneg p) hv
  rw [← mixC_J _ hv,← mix_ofReal,Complex.norm_real,energy] at h
  exact h

private theorem weighted_signed (ψ φ : Test (Columns k))
    (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (Function.uncurry (fun V p =>
      (ψ.reject p-φ.reject p) * (weight l V * L V v p))) (volume.prod (columnsLaw 0 0)) := by
  let T (τ : Test (Columns k)) : Test ((Fin k → ℝ) × Columns k) :=
    ⟨τ.reject ∘ Prod.snd,τ.measurable.comp measurable_snd,fun x => τ.bounds x.2⟩
  have hi := mixture_joint_integrable (k := k) hl hv
  simp only [sub_mul]
  exact ((T ψ).mul_integrable hi).sub ((T φ).mul_integrable hi)

private theorem signed_inner (ψ φ : Test (Columns k)) (l : ℝ)
    (hv : v ∈ Icc (0:ℝ) 1) (V : Fin k → ℝ) :
    signedGain ψ φ V v * weight l V =
      ∫ p, (ψ.reject p-φ.reject p) * (weight l V * L V v p) ∂columnsLaw 0 0 := by
  rw [signedGain_eq ψ φ V hv,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-- `eq:ABC`. The tilted Gaussian integral of the signed gain is absolute. -/
theorem mixture_gain_integrable (ψ φ : Test (Columns k))
    (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (fun V => signedGain ψ φ V v * weight l V) := by
  simp_rw [signed_inner ψ φ l hv]
  exact (weighted_signed ψ φ hl hv).integral_prod_left

/-- `eq:ABC`. For a fixed lag and angle the integral over mean vectors
is the signed central expectation of the angular kernel. -/
theorem mixture_identity (ψ φ : Test (Columns k))
    (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (↑(∫ V, signedGain ψ φ V v * weight l V):ℂ) =
      ∫ p, (↑(ψ.reject p-φ.reject p):ℂ) *
        J l (colSq p.2) (yStat p) (dStat p) v ∂columnsLaw 0 0 := by
  simp_rw [signed_inner ψ φ l hv]
  rw [integral_integral_swap (weighted_signed ψ φ hl hv),← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [integral_const_mul,weight_integral hl.1,Complex.ofReal_mul,mix_ofReal,mixC_J _ hv]

/-- `eq:ABC`. Conditional similarity removes any term depending only
on T. This also applies after the reference term has been integrated
over the lag or the angle. -/
theorem conditional_zero {α : ℝ} {ψ φ : Test (Columns k)}
    (hψ : CondSimilar α ψ) (hφ : CondSimilar α φ) (f : (Fin k → ℝ) → ℂ) :
    (∫ p, (↑(ψ.reject p-φ.reject p):ℂ) * f p.2 ∂columnsLaw 0 0) = 0 := by
  by_cases hi : Integrable (fun p => (↑(ψ.reject p-φ.reject p):ℂ) * f p.2) (columnsLaw 0 0)
  · rw [columnsLaw,integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψ 0,hφ 0] with T h₁ h₂
    have hin (τ : Test (Columns k)) :
        Integrable (fun S => τ.reject (S,T)) (Conditional.gaussian 0) :=
      (show Test (Fin k → ℝ) from
        ⟨fun S => τ.reject (S,T),τ.measurable.comp (measurable_id.prodMk measurable_const),
          fun S => τ.bounds (S,T)⟩).integrable _
    simp only [conditionalRejection] at h₁ h₂
    simp only [integral_mul_const,integral_complex_ofReal,integral_sub (hin ψ) (hin φ),h₁,h₂,
      sub_self,Complex.ofReal_zero,zero_mul,Pi.zero_apply]
  exact integral_undef hi

/-- `eq:ABC`. The reference observation has zero signed central integral. -/
theorem reference_zero {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} (h : Rates.feasible C n hα ψ) (z : ℂ) (v : ℝ) :
    (∫ p, (↑(ψ.reject p-(asTest (knownRule n hα) (n+2)).reject p):ℂ) *
      J z (colSq p.2) (knownCritical n α (colSq p.2)) 0 v ∂columnsLaw 0 0) = 0 :=
  conditional_zero (Rates.feasible_similar h) (known_clrt_condSimilar n hα)
    (fun T => J z (colSq T) (knownCritical n α (colSq T)) 0 v)

/-- `eq:ABC`. Absolute convergence of the reference integral at subcritical
scales follows from the uniform upper bound on the critical value. -/
theorem reference_integrable (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ φ : Test (Columns k)) {z : ℂ} (hz : z.re ∈ Ico (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (fun p => (↑(ψ.reject p-φ.reject p):ℂ) *
      J z (colSq p.2) (knownCritical n α (colSq p.2)) 0 v) (columnsLaw 0 0) := by
  refine weighted_integrable ψ φ (f := fun q _ _ => J z q (knownCritical n α q) 0 v)
    (H := Real.exp (z.re*knownCritical n α 0/2)) hz.2 0 ?_ ?_
  · have hm := knownCritical_measurable n hα
    unfold J
    fun_prop
  intro q y d hq hy hd
  have hc : 0 < knownCritical n α q := FirstOrder.cutoff_positive (n+1) hα q
  have hu : knownCritical n α q ≤ knownCritical n α 0 := FirstOrder.cutoff_upper (n+1) hα q
  refine (norm_J_le hz.1 hq hc.le le_rfl hv).trans ?_
  rw [pow_zero,mul_one,← Real.exp_add,← add_div,← mul_add]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hz.1) (by norm_num))

end CLRT.ABC
