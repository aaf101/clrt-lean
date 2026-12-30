module

public import CLRT.CriticalGainEnvelope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder Volterra

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))} {v η R P : ℝ}

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {ν ε D ρ ξ t : ℝ} {z : ℂ}

variable {K : ℂ → ℝ → ℝ → ℂ} {M : ℝ}

/-- The zero-angle endpoint of `eq:ABC` on the region of bounded radii
is integrable and holomorphic across one. -/
theorem discarded_gain_zero (hf : Rates.feasible C n hα ψ) (h : CriticalBranch V s)
    (hw : Solution V F s w 1 D ν ε) (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hr : ∀ z ∈ V, D < z.re) (R : ℝ) :
    let K := fun z => H s w ν D z (n+2)
    let g := gainAngle ψ (clrtLevel n hα).1 K
    AnalyticAt ℂ (fun z => ∫ W in {W | Q W < R}, (v:ℂ)^(s z+1)*g W z 0) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1, IntegrableOn (fun W => (v:ℂ)^(s z+1)*g W z 0) {W | Q W < R} := by
  intro K g
  obtain ⟨M,hM,hb⟩ := gainAngle_bounds hf h hw hd hν hv he zero_lt_one
  let S := {W : Fin (n+2) → ℝ | Q W < R}
  have hm : MeasurableSet S := measurableSet_lt (by unfold Q colSq; fun_prop) measurable_const
  let J (z : ℂ) := S.indicator (fun W => g W z 0)
  have hi := radialGain_integrable (k := n+2) (M*Real.exp (2*R)) (by norm_num : (-1:ℝ)<0)
  have hh : ∀ᶠ z : ℂ in 𝓝 1, Measurable (J z) ∧ ∀ W, AnalyticAt ℂ (fun z => J z W) z ∧
      ‖J z W‖ ≤ radialGain (M*Real.exp (2*R)) (-1) W := by
    filter_upwards [hb,h.opened.mem_nhds h.contains] with z hz hi
    refine ⟨((gainAngle_measurable hf (H_measurable h hw hd.1 hi _)).comp
      (measurable_id.prodMk measurable_const)).indicator hm,?_⟩
    intro W
    by_cases hp : W ∈ S
    · simp only [J,indicator_of_mem hp]
      have hx := left_mem_Icc.mpr hv.le
      refine ⟨analyticAt_const.mul (H_analytic_lag
        (Or.inr ⟨rfl,rfl,h⟩ : LagBranch V s 1 1) hw hd.1 hν hv he hr (n+2) (Q W) hx z hi),
        ((hz 1 (Or.inl rfl) W 0 hx).1).trans ?_⟩
      change Q W < R at hp
      unfold radialGain
      rw [mul_right_comm M (Real.exp _),mul_assoc (M*_ ^ 2),← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    simp only [J,indicator_of_notMem hp,norm_zero]
    exact ⟨analyticAt_const,radialGain_nonneg (by positivity) _ _⟩
  obtain ⟨ha,hint⟩ := gain_analytic_integral J hi hh
  have hp : AnalyticAt ℂ (fun z => (v:ℂ)^(s z+1)) 1 :=
    analyticAt_const.cpow ((h.analytic _ h.contains).add analyticAt_const)
      (Complex.mem_slitPlane_iff.mpr (Or.inl hv))
  refine ⟨?_,hint.mono fun z hz => ?_⟩
  · simp_rw [integral_const_mul]
    simp only [J,integral_indicator hm,S] at ha
    exact hp.mul ha
  · exact ((integrable_indicator_iff hm).mp hz).const_mul _

/-- On the real left interval both the centered angular integral and
the endpoint term are absolutely integrable. -/
theorem gain_left (hf : Rates.feasible C n hα ψ) (h : CriticalBranch V s)
    (hw : Solution V F s w 1 D ν ε) (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) :
    let K := fun z => H s w ν D z (n+2)
    let g := gainAngle ψ (clrtLevel n hα).1 K
    ∀ᶠ t : ℝ in 𝓝[<] 1,
      Measurable (fun p : (Fin (n+2) → ℝ) × ℝ => g p.1 t p.2) ∧
      Integrable (fun p => g p t 0) ∧
      Integrable (Function.uncurry (gainDiff ψ (clrtLevel n hα).1 s K t)) (gainLaw (n+2) v) := by
  intro K g
  obtain ⟨M,hM,hb⟩ := gainAngle_bounds hf h hw hd hν hv he zero_lt_one
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  filter_upwards [ht.eventually hb,ht.eventually (h.opened.eventually_mem h.contains),
    self_mem_nhdsWithin,(eventually_gt_nhds hd.2).filter_mono nhdsWithin_le_nhds] with t hu hi hu' hl
  have ht' : 1-1/t < 0 := sub_neg.mpr ((one_lt_div (hd.1.trans hl)).mpr hu')
  have hm : Measurable (Function.uncurry (K t)) := H_measurable h hw hd.1 hi _
  have hm' := gainAngle_measurable hf hm
  have hb' := hu _ (Or.inr ⟨t,rfl,hl,rfl⟩)
  refine ⟨hm',?_, gainDiff_joint (h.strip _ hi).1 ht' hb' (gainDiff_measurable hf s hm)⟩
  exact (radialGain_integrable M ht').mono'
    (hm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun W => (hb' W 0 (left_mem_Icc.mpr hv.le)).1)

end CLRT.ABC
