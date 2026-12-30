module

public import CLRT.ABCAmplitude
public import CLRT.AngularRegular
public import CLRT.AnalyticAverage
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Power weighted integrals on compact and open parameter sets for
the mixed kernels of `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Metric Topology MeasureTheory
namespace CLRT.ABC

variable {X : Type*} [TopologicalSpace X] {D : Set X}
  {a : X → ℂ} {v : ℝ} {f : X → ℝ → ℂ}

private theorem power_envelope (hD : IsCompact D)
    (hc : ContinuousOn a D) (ha : ∀ z ∈ D, -1 < (a z).re)
    (hb : ∃ B : ℝ, ∀ z ∈ D, ∀ x ∈ Ioc (0:ℝ) v, ‖f z x‖ ≤ B) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioc (0:ℝ) v) ∧
      ∀ z ∈ D, ∀ x ∈ Ioc (0:ℝ) v, ‖(x:ℂ)^(a z) * f z x‖ ≤ b x := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    exact ⟨fun _ => 0,integrableOn_zero,fun _ hz => False.elim hz⟩
  obtain ⟨B,hB⟩ := hb
  obtain ⟨p,hp,hmin⟩ := hD.exists_isMinOn h (Complex.continuous_re.comp_continuousOn hc)
  obtain ⟨q,hq,hmax⟩ := hD.exists_isMaxOn h (Complex.continuous_re.comp_continuousOn hc)
  refine ⟨fun x => (x^(a p).re + x^(a q).re) * B,
    (((intervalIntegral.intervalIntegrable_rpow' (ha p hp)).1).add
      (intervalIntegral.intervalIntegrable_rpow' (ha q hq)).1).mul_const _,?_⟩
  intro z hz x hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  refine mul_le_mul ?_ (hB z hz x hx) (norm_nonneg _)
    (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _))
  rcases le_total x 1 with he|he
  · exact (Real.rpow_le_rpow_of_exponent_ge hx.1 he (hmin hz)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.1.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le he (hmax hz)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _))

private theorem power_meas (a : ℂ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ioc (0:ℝ) v)) :
    AEStronglyMeasurable (fun x : ℝ => (x:ℂ)^a * g x) (volume.restrict (Ioc 0 v)) := by
  have hc : ContinuousOn (fun x : ℝ => (x:ℂ)^a) (Ioc 0 v) :=
    Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
      (fun _ hx => Complex.ofReal_mem_slitPlane.mpr hx.1)
  exact (hc.mul hg).aestronglyMeasurable measurableSet_Ioc

/-- `eq:ABC`. Compact parameter sets permit a single integrable envelope
when the real part of the exponent stays above minus one. -/
theorem power_continuousOn [FirstCountableTopology X] (hD : IsCompact D)
    (hc : ContinuousOn a D) (ha : ∀ z ∈ D, -1 < (a z).re)
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ Ioc (0:ℝ) v))
    (hb : ∃ B : ℝ, ∀ z ∈ D, ∀ x ∈ Ioc (0:ℝ) v, ‖f z x‖ ≤ B) :
    ContinuousOn (fun z => ∫ x in Ioc (0:ℝ) v, (x:ℂ)^(a z) * f z x) D := by
  obtain ⟨b,hi,h⟩ := power_envelope hD hc ha hb
  refine continuousOn_of_dominated (bound := b) ?_ ?_ hi ?_
  · intro z hz
    exact power_meas _ (hf.comp (f := fun x => (z,x)) (by fun_prop) (fun _ hx => ⟨hz,hx⟩))
  · intro z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact h z hz x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (continuousOn_const.cpow hc (fun _ _ => Complex.ofReal_mem_slitPlane.mpr hx.1)).mul
      (hf.comp (f := fun z => (z,x)) (by fun_prop) (fun _ hz => ⟨hz,hx⟩))

/-- `eq:ABC`. Local bounds on the factor and a strict exponent inequality
give holomorphy under the power-weighted integral. -/
theorem power_analytic {V : Set ℂ} {a : ℂ → ℂ} {f : ℂ → ℝ → ℂ}
    (ho : IsOpen V) (hc : AnalyticOnNhd ℂ a V) (ha : ∀ z ∈ V, -1 < (a z).re)
    (hf : ∀ z ∈ V, ContinuousOn (f z) (Ioc (0:ℝ) v))
    (hg : ∀ x ∈ Ioc (0:ℝ) v, AnalyticOnNhd ℂ (fun z => f z x) V)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ V →
      ∃ B : ℝ, ∀ z ∈ K, ∀ x ∈ Ioc (0:ℝ) v, ‖f z x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z => ∫ x in Ioc (0:ℝ) v, (x:ℂ)^(a z) * f z x) V := by
  classical
  let G := fun z x => if z ∈ V ∧ x ∈ Ioc (0:ℝ) v then (x:ℂ)^(a z)*f z x else 0
  have hm (z : ℂ) : AEStronglyMeasurable (G z) (volume.restrict (Ioc 0 v)) := by
    by_cases hz : z ∈ V
    · refine (power_meas (a z) (hf z hz)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (ite_eq_left ⟨hz,hx⟩).symm
    · simp only [G,hz,false_and,↓reduceIte]
      exact aestronglyMeasurable_const
  have hd (x : ℝ) : DifferentiableOn ℂ (fun z => G z x) V := by
    by_cases hx : x ∈ Ioc (0:ℝ) v
    · have hp : AnalyticOnNhd ℂ (fun z => (x:ℂ)^(a z)) V :=
        fun z hz => analyticAt_const.cpow (hc z hz) (Complex.ofReal_mem_slitPlane.mpr hx.1)
      exact (hp.mul (hg x hx)).differentiableOn.congr (fun _ hz => ite_eq_left ⟨hz,hx⟩)
    · exact (differentiableOn_const _).congr (fun _ _ => ite_eq_right (fun h => hx h.2))
  have hi : AnalyticOnNhd ℂ (fun z => ∫ x in Ioc (0:ℝ) v, G z x) V := by
    refine analytic_integral_on ho hm hd ?_
    intro z hz
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    obtain ⟨b,hI,hB⟩ := power_envelope (isCompact_closedBall _ _)
      (hc.continuousOn.mono hs) (fun _ hx => ha _ (hs hx))
      (hb _ (isCompact_closedBall _ _) hs)
    refine ⟨b,hI,_,closedBall_mem_nhds z hr,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro y hy
    simp only [G,hs hy,hx,and_self,↓reduceIte]
    exact hB y hy x hx
  exact hi.congr ho (fun _ hz => setIntegral_congr_fun measurableSet_Ioc
    (fun _ hx => ite_eq_left ⟨hz,hx⟩))

end CLRT.ABC
