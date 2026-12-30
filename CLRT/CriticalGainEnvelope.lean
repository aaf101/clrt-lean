module

public import CLRT.CriticalGainBounds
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

/-- Difference after subtracting the derivative at zero and inserting
the singular angular power in `eq:ABC`. -/
def gainDiff (ψ φ : Test (Columns k)) (s : ℂ → ℂ) (K : ℂ → ℝ → ℝ → ℂ) (z : ℂ)
    (W : Fin k → ℝ) (x : ℝ) :=
  (x:ℂ)^(s z) * (gainAngle ψ φ K W z x - gainAngle ψ φ K W z 0)

theorem gainDiff_measurable (hf : Rates.feasible C n hα ψ) (s : ℂ → ℂ)
    (hm : Measurable (Function.uncurry (K z))) :
    Measurable (Function.uncurry (gainDiff ψ (clrtLevel n hα).1 s K z)) := by
  have hh := gainAngle_measurable hf hm
  unfold Function.uncurry gainDiff
  exact Measurable.mul (by fun_prop)
    (hh.sub (hh.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ))))))

private theorem quarter_saving (hη : 0 < η) (hR : 0 < R)
    (hv : v < 1) (hx : x ∈ Ioc (0:ℝ) (gainCut v η R P)) :
    x^((1:ℝ)/4) ≤ Real.exp (η*R/4 - η*P/4) := by
  have hu := hx.2
  unfold gainCut at hu
  split at hu
  · rename_i hi
    exact (Real.rpow_le_one hx.1.le (hu.trans hv.le) (by norm_num)).trans
      (Real.one_le_exp_iff.mpr (by nlinarith))
  · refine (Real.rpow_le_rpow hx.1.le hu (show (0:ℝ) ≤ 1/4 by norm_num)).trans ?_
    rw [← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)

theorem gainDiff_bound (hx : x ∈ Ioc (0:ℝ) v) {ψ φ : Test (Columns k)}
    (hb : AngleBound ψ φ K v M ρ z) (W : Fin k → ℝ) :
    ‖gainDiff ψ φ s K z W x‖ ≤ radialGain M ρ W * x^((s z).re+1) := by
  rw [gainDiff,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Real.rpow_add_one hx.1.ne']
  exact (mul_le_mul_of_nonneg_left (hb W _ (Ioc_subset_Icc_self hx)).2
    (Real.rpow_nonneg hx.1.le _)).trans_eq (by ring)

theorem gainDiff_small (hη : 0 < η) (hR : 0 < R) (hv : v ∈ Ioo (0:ℝ) 1)
    (hR' : Real.exp (-η*R) ≤ v) (hM : 0 < M) (hs : -3/2 < (s z).re)
    {ψ φ : Test (Columns k)} (hb : AngleBound ψ φ K v M (η/8) z)
    (W : Fin k → ℝ) (hx : x ∈ Ioc (0:ℝ) (gainCut v η R (Q W))) :
    ‖gainDiff ψ φ s K z W x‖ ≤
      radialGain (M*Real.exp (η*R/4)) (-(η/8)) W * x^(-(3:ℝ)/4) := by
  have hu := hx.2.trans (gainCut_mem hv.1 hη hR' _).2
  refine (gainDiff_bound ⟨hx.1,hu⟩ hb W).trans ?_
  have hle : x^((s z).re+1) ≤ x^(-(3:ℝ)/4) * x^((1:ℝ)/4) := by
    rw [← Real.rpow_add hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 (hu.trans hv.2.le) (by linarith)
  have he := hle.trans (mul_le_mul_of_nonneg_left (quarter_saving hη hR hv.2 hx)
    (Real.rpow_nonneg hx.1.le _))
  refine (mul_le_mul_of_nonneg_left he (radialGain_nonneg hM.le _ _)).trans_eq ?_
  unfold radialGain
  have heq : Real.exp (η/8*Q W) * Real.exp (η*R/4-η*Q W/4) =
      Real.exp (η*R/4) * Real.exp (-(η/8)*Q W) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  linear_combination M * (1+Q W)^2 * x^(-(3:ℝ)/4) * heq

theorem gainDiff_integrable {ψ φ : Test (Columns k)} 
    (hs : -3/2 < (s z).re) (hb : AngleBound ψ φ K v M ρ z)
    (hm : Measurable (Function.uncurry (gainDiff ψ φ s K z))) (W : Fin k → ℝ) :
    IntegrableOn (gainDiff ψ φ s K z W) (Ioc (0:ℝ) v) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
    (by linarith : -1 < (s z).re+1)).1.const_mul (radialGain M ρ W)
  exact hi.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => gainDiff_bound hx hb W)


theorem gainDiff_joint {ψ φ : Test (Columns k)} (hs : -3/2 < (s z).re)
    (hρ : ρ < 0) (hb : AngleBound ψ φ K v M ρ z)
    (hm : Measurable (Function.uncurry (gainDiff ψ φ s K z))) :
    Integrable (Function.uncurry (gainDiff ψ φ s K z)) (gainLaw k v) := by
  have hi := (radialGain_integrable (k := k) M hρ).mul_prod
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
      (by linarith : -1 < (s z).re+1)).1
  exact hi.mono' hm.aestronglyMeasurable
    ((gainLaw_mem k v).mono fun _ hx => gainDiff_bound hx hb _)

/-- Region containing the entire small-radius part and the exponentially
short angular intervals at large radii. -/
def gainDrop (k : ℕ) (v η R : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | p.2 ∈ Ioc 0 (gainCut v η R (Q p.1))}

theorem gainDrop_measurable (k : ℕ) (v η R : ℝ) : MeasurableSet (gainDrop k v η R) := by
  have hm : Measurable (fun W : Fin k → ℝ => gainCut v η R (Q W)) := by
    unfold gainCut Q colSq
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hm.comp measurable_fst))

private def major (M v η R : ℝ) (p : (Fin k → ℝ) × ℝ) :=
  radialGain (M*Real.exp (η*R/4)) (-(η/8)) p.1 *
    (Ioc (0:ℝ) v).indicator (fun x => x^(-(3:ℝ)/4)) p.2

private theorem major_integrable (v R M : ℝ) (hη : 0 < η) :
    Integrable (major (k := k) M v η R) (volume.prod volume) :=
  (radialGain_integrable _ (by linarith : -(η/8) < 0)).mul_prod
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v)
      (by norm_num : -1 < -(3:ℝ)/4)).1.integrable_indicator measurableSet_Ioc)

private theorem major_bound (hη : 0 < η) (hR : 0 < R) (hv : v ∈ Ioo (0:ℝ) 1)
    (hR' : Real.exp (-η*R) ≤ v) (hM : 0 < M) (hs : -3/2 < (s z).re)
    {ψ φ : Test (Columns k)} (hb : AngleBound ψ φ K v M (η/8) z)
    (p : (Fin k → ℝ) × ℝ) :
    ‖(gainDrop k v η R).indicator (Function.uncurry (gainDiff ψ φ s K z)) p‖ ≤
      major M v η R p := by
  unfold major
  by_cases hp : p ∈ gainDrop k v η R
  · have hx : p.2 ∈ Ioc (0:ℝ) v :=
      ⟨hp.1,hp.2.trans (gainCut_mem hv.1 hη hR' _).2⟩
    rw [indicator_of_mem hp, indicator_of_mem hx]
    exact gainDiff_small hη hR hv hR' hM hs hb p.1 hp
  rw [indicator_of_notMem hp,norm_zero]
  exact mul_nonneg (radialGain_nonneg (by positivity) _ _)
    (indicator_nonneg (s := Ioc (0:ℝ) v) (f := fun x : ℝ => x^(-(3:ℝ)/4)) (fun _ hx => Real.rpow_nonneg hx.1.le _) _)

/-- Local integration rule for a common envelope on a possibly smaller
neighborhood of one. -/
theorem gain_analytic_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℂ → X → ℂ) {B : X → ℝ} (hi : Integrable B μ)
    (h : ∀ᶠ z : ℂ in 𝓝 1, Measurable (F z) ∧
      ∀ p, AnalyticAt ℂ (fun z => F z p) z ∧ ‖F z p‖ ≤ B p) :
    AnalyticAt ℂ (fun z => ∫ p, F z p ∂μ) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1, Integrable (F z) μ := by
  classical
  obtain ⟨U,hsub,ho,hu⟩ := mem_nhds_iff.mp h
  let G (z : ℂ) := if z ∈ U then F z else fun _ => (0:ℂ)
  have he {z : ℂ} (hz : z ∈ U) : G z = F z := ite_eq_left hz
  have hm (z : ℂ) : AEStronglyMeasurable (G z) μ := by
    by_cases hz : z ∈ U
    · rw [he hz]
      exact (hsub hz).1.aestronglyMeasurable
    · rw [show G z = _ from ite_eq_right hz]
      exact aestronglyMeasurable_const
  have ha : AnalyticOnNhd ℂ (fun z => ∫ p, G z p ∂μ) U := by
    refine analytic_integral_on ho hm (fun p => ?_) (fun z hz => ?_)
    · exact (show DifferentiableOn ℂ (fun z => F z p) U from fun z hz =>
        ((hsub hz).2 p).1.differentiableAt.differentiableWithinAt).congr
          (fun _ hy => congrFun (he hy) _)
    · refine ⟨B,hi,U,ho.mem_nhds hz,ae_of_all _ fun p y hy => ?_⟩
      rw [he hy]
      exact ((hsub hy).2 p).2
  refine ⟨(ha 1 hu).congr ?_,?_⟩
  · filter_upwards [ho.mem_nhds hu] with z hz
    rw [he hz]
  · filter_upwards [h] with z hz
    exact hi.mono' hz.1.aestronglyMeasurable (ae_of_all _ fun p => (hz.2 p).2)

theorem discarded_integral {F : (Fin k → ℝ) → ℝ → ℂ}
    (hi : Integrable ((gainDrop k v η R).indicator (Function.uncurry F))
      (volume.prod volume)) :
    (∫ p, (gainDrop k v η R).indicator (Function.uncurry F) p ∂volume.prod volume) =
      (∫ W, ∫ x in Ioc (0:ℝ) (gainCut v η R (Q W)), F W x) ∧
    Integrable (fun W => ∫ x in Ioc (0:ℝ) (gainCut v η R (Q W)), F W x) := by
  have he (W : Fin k → ℝ) :
      (∫ x, (gainDrop k v η R).indicator (Function.uncurry F) (W,x)) =
        ∫ x in Ioc (0:ℝ) (gainCut v η R (Q W)), F W x :=
    by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases h : x ∈ Ioc (0:ℝ) (gainCut v η R (Q W))
      · rw [indicator_of_mem (show (W,x) ∈ gainDrop k v η R from h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (show (W,x) ∉ gainDrop k v η R from h), indicator_of_notMem h]
  rw [integral_prod _ hi]
  simpa only [he] using And.intro (rfl :
    (∫ W, ∫ x, (gainDrop k v η R).indicator (Function.uncurry F) (W,x)) = _)
    hi.integral_prod_left

/-- Holomorphy of the normalized, centered angular integral over the
discarded region. The angle is integrated first, as in `eq:ABC`. -/
theorem discarded_gain (hf : Rates.feasible C n hα ψ) (h : CriticalBranch V s)
    (hw : Solution V F s w 1 D ν ε) (hd : D ∈ Ioo (0:ℝ) 1) (hν : 0 < ν)
    (hv : 0 < v) (he : v*(1+Real.exp ε)<1) (hr : ∀ z ∈ V, D < z.re)
    (hη : 0 < η) (hR : 0 < R) (hR' : Real.exp (-η*R) ≤ v) :
    let K := fun z => H s w ν D z (n+2)
    let g := gainDiff ψ (clrtLevel n hα).1 s K
    AnalyticAt ℂ (fun z => ∫ W, ∫ x in Ioc (0:ℝ) (gainCut v η R (Q W)), g z W x) 1 ∧
      ∀ᶠ z : ℂ in 𝓝 1,
        Integrable (fun W => ∫ x in Ioc (0:ℝ) (gainCut v η R (Q W)), g z W x) ∧
        Integrable ((gainDrop (n+2) v η R).indicator (Function.uncurry (g z)))
          (volume.prod volume) := by
  intro K g
  obtain ⟨M,hM,hb⟩ := gainAngle_bounds hf h hw hd hν hv he
    (show 0 < η/8 by positivity)
  let G := fun z => (gainDrop (n+2) v η R).indicator (Function.uncurry (g z))
  have hv' := Kummer.amplitude_radius hv he
  have ha (W : Fin (n+2) → ℝ) {x : ℝ} (hx : x ∈ Icc 0 v) :
      AnalyticOnNhd ℂ (fun z => gainAngle ψ (clrtLevel n hα).1 K W z x) V :=
    fun z hz => analyticAt_const.mul (H_analytic_lag
      (Or.inr ⟨rfl,rfl,h⟩ : LagBranch V s 1 1) hw hd.1 hν hv he hr (n+2) (Q W) hx z hz)
  have hh : ∀ᶠ z : ℂ in 𝓝 1, Measurable (G z) ∧ ∀ p,
      AnalyticAt ℂ (fun z => G z p) z ∧ ‖G z p‖ ≤ major M v η R p := by
    filter_upwards [hb,h.opened.mem_nhds h.contains] with z hz hi
    refine ⟨(gainDiff_measurable hf s (H_measurable h hw hd.1 hi _)).indicator
      (gainDrop_measurable _ _ _ _),fun p => ⟨?_,major_bound hη hR ⟨hv,hv'⟩ hR' hM
        (h.strip _ hi).1 (hz _ (Or.inl rfl)) p⟩⟩
    by_cases hp : p ∈ gainDrop (n+2) v η R
    · have hx : p.2 ∈ Icc (0:ℝ) v :=
        ⟨hp.1.le,hp.2.trans (gainCut_mem hv hη hR' _).2⟩
      simp only [G,indicator_of_mem hp,Function.uncurry,g,gainDiff]
      exact (analyticAt_const.cpow (h.analytic z hi)
        (Complex.mem_slitPlane_iff.mpr (Or.inl hp.1))).mul
          ((ha p.1 hx z hi).sub (ha p.1 (left_mem_Icc.mpr hv.le) z hi))
    simp only [G,indicator_of_notMem hp]
    exact analyticAt_const
  obtain ⟨hdiff,hint⟩ := gain_analytic_integral G (major_integrable v R M hη) hh
  exact ⟨hdiff.congr (hint.mono fun _ hz => (discarded_integral hz).1),
    hint.mono fun _ hz => ⟨(discarded_integral hz).2,hz⟩⟩

end CLRT.ABC
