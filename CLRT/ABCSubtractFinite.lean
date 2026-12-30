module

public import CLRT.ABCAnalytic
public import CLRT.ABCDefs
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact cancellation of the two finite-part corrections in `eq:ABC`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric CLRT.Kummer CLRT.Volterra
namespace CLRT.ABC

variable {d v : ℝ}

/-- `eq:ABC`. Fubini with lag and angle as the inner integrals. -/
theorem joint_data_fubini {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : ℝ × ℝ × X → ℂ} (hi : Integrable f (joint d v μ)) :
    Integrable (fun p => ∫ ξ in Ioc (0:ℝ) d, ∫ x in Ioc (0:ℝ) v, f (ξ,x,p)) μ ∧
    (∫ p, f p ∂joint d v μ) =
      ∫ p, (∫ ξ in Ioc (0:ℝ) d, ∫ x in Ioc (0:ℝ) v, f (ξ,x,p)) ∂μ := by
  let α : Measure ℝ := volume.restrict (Ioc (0:ℝ) d)
  let β : Measure ℝ := volume.restrict (Ioc (0:ℝ) v)
  have hp := measurePreserving_prodAssoc α β μ
  have hj := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (fun p => ∫ r, f (r.1,r.2,p) ∂α.prod β) =ᵐ[μ]
      (fun p => ∫ ξ, ∫ x, f (ξ,x,p) ∂β ∂α) := by
    filter_upwards [hj.prod_left_ae] with p h
    exact integral_prod (fun r => f (r.1,r.2,p)) h
  refine ⟨hj.integral_prod_right.congr he,?_⟩
  exact (hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding f).symm.trans
    ((integral_prod_symm _ hj).trans (integral_congr_ae he))

private theorem finite_integrable {s : ℂ} {R : ℝ} {g : ℂ → ℂ}
    (hs : -1 < s.re) (hv : 0 < v) (hR : v < R)
    (hg : AnalyticOnNhd ℂ g (closedBall (0:ℂ) R)) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s-1)*(g x-g 0)) volume 0 v := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg.continuousOn
  have hm : MapsTo g (ball (0:ℂ) R) (closedBall (g 0) (2*M)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ (ball_subset_closedBall hy))
      (hM _ (mem_closedBall_self (hv.trans hR).le)))
  have hx (x : ℝ) (hx : x ∈ Icc 0 v) : (x:ℂ) ∈ ball (0:ℂ) R := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1]
    exact hx.2.trans_lt hR
  have hc : ContinuousOn (fun x : ℝ => g x) (Icc 0 v) :=
    hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hi => ball_subset_closedBall (hx _ hi))
  have h (x : ℝ) (hi : x ∈ Icc 0 v) : ‖g x-g ↑(0:ℝ)‖ ≤ (2*M/R)*x := by
    have hd := Complex.norm_dslope_le_div_of_mapsTo_ball
      (hg.differentiableOn.mono ball_subset_closedBall) hm (hx x hi)
    rw [Complex.ofReal_zero,← sub_smul_dslope, norm_smul,sub_zero,Complex.norm_of_nonneg hi.1,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hd hi.1
  simpa only [Complex.ofReal_zero] using finitePart_integrable hs hv hc h

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {c L ν ε : ℝ} {z : ℂ} {ξ : ℝ}

private theorem centered_integrable (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hz : z ∈ V) (hξ : ξ ∈ Icc 0 d)
    (q y b : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x:ℂ)^(s z-1) *
      (A s w z ξ x * J (z-ξ) q y b x - A s w z ξ 0 * J (z-ξ) q y b 0)) volume 0 v := by
  have hp : 0 < 1+Real.exp ε := by positivity
  obtain ⟨R,hR,hR'⟩ := exists_between ((lt_div_iff₀ hp).mpr he)
  have hg := factorJ_analytic h hw (hv.trans hR) ((lt_div_iff₀ hp).mp hR') hz hξ q y b
  refine (finite_integrable (h.strip _ hz).1 hv hR hg).congr ?_
  rw [uIoc_of_le hv.le]
  intro x hx
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.trans (amplitude_radius hv he).le⟩
  have h0 := angularJ_real (z-ξ) q y b (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  rw [Complex.ofReal_zero] at h0
  simp only [factorJ,A,angularJ_real _ _ _ _ hx',h0,Complex.ofReal_zero]

/-- `eq:ABC`. With q fixed, the angular kernel at zero does not
depend on the two replacement coordinates. Thus the finite parts
cancel exactly in the difference. -/
theorem innerJ_sub (h : Branch V s c L) (hw : Solution V F s w c d ν ε)
    (hv : 0 < v) (he : v*(1+Real.exp ε) < 1) (hz : z ∈ V) (hξ : ξ ∈ Icc 0 d)
    (q y₁ d₁ y₂ d₂ : ℝ) :
    innerJ s w z ξ q y₁ d₁ v - innerJ s w z ξ q y₂ d₂ v =
      ∫ x in Ioc (0:ℝ) v, (x:ℂ)^(s z-1) * A s w z ξ x *
        (J (z-ξ) q y₁ d₁ x - J (z-ξ) q y₂ d₂ x) := by
  have h0 : J (z-ξ) q y₁ d₁ 0 = J (z-ξ) q y₂ d₂ 0 := by simp [J]
  have h₁ := centered_integrable h hw hv he hz hξ q y₁ d₁
  have h₂ := centered_integrable h hw hv he hz hξ q y₂ d₂
  simp only [innerJ,finitePart,add_sub_add_comm]
  rw [← intervalIntegral.integral_sub h₁ h₂, h0, sub_self,add_zero,
    intervalIntegral.integral_of_le hv.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only
  ring

end CLRT.ABC
