module

public import CLRT.ABCGainFactor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute convergence and the mixture identity for the gain in `eq:ABC`

An upper bound proportional to the angle cancels the singular power
at zero. A strictly subcritical radial tilt absorbs the remaining
quadratic factor in the mean vector.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory CLRT.Kummer CLRT.AngularMixture CLRT.FirstOrder
namespace CLRT.ABC

variable {D v L α : ℝ} {k n : ℕ} {s ω : ℂ} {w : ℕ → ℝ → ℂ}
variable {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1} {ψ : Test (Columns (n+2))}

private theorem exp_Q_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun V : Fin k → ℝ => Real.exp (-c * Q V)) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
    (f := fun _ t => Real.exp (-(c/2) * t^2)) (fun _ => integrable_exp_neg_mul_sq (half_pos hc))
  have he (V : Fin k → ℝ) : -c * Q V = -(c/2) * ∑ i, V i^2 := by
    unfold Q colSq
    ring
  simpa only [volume_pi,he,Finset.mul_sum,Real.exp_sum] using h

private theorem Q_decay {c q t : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (ht : t ≤ -(2*c)) :
    q * Real.exp (t * q) ≤ c⁻¹ * Real.exp (-c * q) := by
  have hb : c*q ≤ Real.exp (c*q) := by linarith [Real.add_one_le_exp (c*q)]
  rw [← div_eq_inv_mul,le_div_iff₀ hc,mul_right_comm,mul_comm q]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ht hq])

/-- `eq:ABC`. One integrable Gaussian envelope controls the quadratic
factor times every tilted density in the lag interval. -/
theorem weight_Q_integrable (k : ℕ) (hL : L ∈ Ioo D (1:ℝ)) (hd : 0 < D) :
    ∃ F : (Fin k → ℝ) → ℝ, Integrable F ∧
      ∀ ξ ∈ Icc (0:ℝ) D, ∀ V, Q V * weight (L-ξ) V ≤ F V := by
  let c := (1/L-1)/2
  have hLD := sub_pos.mpr hL.1
  have hc : 0 < c := half_pos (sub_pos.mpr ((one_lt_div (hd.trans hL.1)).mpr hL.2))
  let A := (2 * Real.pi * (L-D)) ^ (-((k:ℝ)/2))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨_,((exp_Q_integrable hc).const_mul c⁻¹).const_mul A,?_⟩
  intro ξ hξ V
  have hl := sub_pos.mpr (hξ.2.trans_lt hL.1)
  have hQ : 0 ≤ Q V := by unfold Q colSq; positivity
  have ht : 1 - 1/(L-ξ) ≤ -(2*c) := by
    unfold c
    linarith [one_div_le_one_div_of_le hl (sub_le_self L hξ.1)]
  have hnorm : (2 * Real.pi * (L-ξ)) ^ (-((k:ℝ)/2)) ≤ A :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hξ.2 L) (by positivity))
      (neg_nonpos.mpr (by positivity))
  rw [weight, mul_left_comm]
  exact mul_le_mul hnorm (Q_decay hc hQ ht) (by positivity) hA.le

private theorem gain_weight_measurable (ψ φ : Test (Columns k)) (L : ℝ) :
    Measurable (fun p : ℝ × ℝ × (Fin k → ℝ) =>
      (↑(signedGain ψ φ p.2.2 p.2.1):ℂ) * weightC (L-p.1) p.2.2) := by
  refine (Complex.measurable_ofReal.comp ((signedGain_continuous ψ φ).measurable.comp
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))).mul ?_
  unfold weightC Q colSq
  fun_prop

/-- `eq:ABC`. Absolute convergence of the gain on the product of the
lag and angle intervals and the complete vector space of means. -/
theorem gainTerm_integrable (h : Rates.feasible C n hα ψ) (hL : L ∈ Ioo D (1:ℝ))
    (hd : D ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hs : -1 < s.re) (hω : 0 < ω.re)
    (hc : ContinuousOn (fun p : ℝ × ℝ => amplitude s (fun m => w m p.1) p.2)
      (Icc 0 D ×ˢ Icc 0 v)) :
    Integrable (gainTerm ψ (clrtLevel n hα).1 s L ω w) (joint D v volume) := by
  obtain ⟨F,hi,hF⟩ := weight_Q_integrable (n+2) hL hd.1
  unfold gainTerm
  simp only [mul_assoc (factor _ _ _ _ _)]
  refine factor_integrable hd hv hs hω hc (gain_weight_measurable _ _ L) hi ?_
  intro ξ hξ x hx V
  have hl := sub_pos.mpr (hξ.2.trans_lt hL.1)
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans hv.2.le⟩
  have h₀ : 0 ≤ signedGain ψ (clrtLevel n hα).1 V x := signedGain_nonneg h V x
  have h₁ : signedGain ψ (clrtLevel n hα).1 V x ≤ x * Q V :=
    (signedGain_le h V hx').trans (min_le_left _ _)
  simp only [← Complex.ofReal_sub,← weight_ofReal hl,norm_mul,Complex.norm_of_nonneg h₀,
    Complex.norm_of_nonneg (weight_pos hl V).le]
  refine (mul_le_mul_of_nonneg_right h₁ (weight_pos hl V).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF ξ (Ioc_subset_Icc_self hξ) V) hx.1.le

/-- `eq:ABC`. Iterated lag, angle and data (or mean-vector) integrals. -/
theorem joint_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : ℝ × ℝ × X → ℂ} (hi : Integrable f (joint D v μ)) :
    (∫ p, f p ∂joint D v μ) =
      ∫ ξ in Ioc (0:ℝ) D, ∫ x in Ioc (0:ℝ) v, ∫ u, f (ξ,x,u) ∂μ := by
  unfold joint at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with ξ hξ
  exact integral_prod _ hξ

/-- `eq:ABC`. At fixed lag and angle, the integral over shifts is the
difference of the observed and reference evaluations. -/
theorem gainTerm_slice (h : Rates.feasible C n hα ψ) (hL : L ∈ Ioo D (1:ℝ))
    {ξ x : ℝ} (hξ : ξ ∈ Ioc 0 D) (hx : x ∈ Icc (0:ℝ) 1) (s ω : ℂ) (w : ℕ → ℝ → ℂ) :
    (∫ V, gainTerm ψ (clrtLevel n hα).1 s L ω w (ξ,x,V)) =
      ∫ u, diffTerm ψ (clrtLevel n hα).1 s L ω w yStat dStat (yRef n α) (fun _ => 0)
        (ξ,x,u) ∂columnsLaw 0 0 := by
  have hl : L-ξ ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr (hξ.2.trans_lt hL.1), (sub_le_self _ hξ.1.le).trans_lt hL.2⟩
  have hg := mixture_identity ψ (clrtLevel n hα).1 hl hx
  have hi := mixture_J_integrable ψ (clrtLevel n hα).1 hl hx
  have hr := reference_integrable n hα ψ (clrtLevel n hα).1
    (z := ↑(L-ξ)) (show (L-ξ:ℝ) ∈ Ico 0 1 from ⟨hl.1.le,hl.2⟩) hx
  have hz := reference_zero h (↑(L-ξ)) x
  simp only [gainTerm,diffTerm,yRef,← Complex.ofReal_sub,← weight_ofReal hl.1,
    mul_assoc (factor _ _ _ _ _),← Complex.ofReal_mul,integral_const_mul,
    integral_complex_ofReal,hg]
  simp only [mul_sub,integral_sub hi hr]
  rw [← mul_sub]
  exact congrArg (fun z => factor s ω w ξ x * z) (sub_eq_self.mpr hz).symm

/-- `eq:ABC`. Integration of the gain over shifts equals integration
of the observed kernel minus the reference kernel under the central law. -/
theorem gainTerm_eq_diffTerm (h : Rates.feasible C n hα ψ) (hL : L ∈ Ioo D (1:ℝ))
    (hv : v ∈ Ioo (0:ℝ) 1)
    (hg : Integrable (gainTerm ψ (clrtLevel n hα).1 s L ω w) (joint D v volume))
    (hdiff : Integrable (diffTerm ψ (clrtLevel n hα).1 s L ω w yStat dStat (yRef n α)
      (fun _ => 0)) (joint D v (columnsLaw 0 0))) :
    (∫ p, gainTerm ψ (clrtLevel n hα).1 s L ω w p ∂joint D v volume) =
      ∫ p, diffTerm ψ (clrtLevel n hα).1 s L ω w yStat dStat (yRef n α) (fun _ => 0) p
        ∂joint D v (columnsLaw 0 0) := by
  rw [joint_integral hg,joint_integral hdiff]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  exact gainTerm_slice h hL hξ ⟨hx.1.le,hx.2.trans hv.2.le⟩ s ω w

end CLRT.ABC
