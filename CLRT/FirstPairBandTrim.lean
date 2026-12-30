module

public import CLRT.FirstPairBand

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Metric

namespace CLRT.FirstOrder
open Inversion

variable {w : ℝ → ℝ} {C : Coordinates} {R : ℝ}

/-- Coefficient density conditional on `|β−β₀| ≥ 1/R²` in the discussion
following `prop:firstorder`. -/
def trimDensity (C : Coordinates) (w : ℝ → ℝ) (R β : ℝ) :=
  (ball C.β₀ (1/R^2))ᶜ.indicator w β / (∫ b in (ball C.β₀ (1/R^2))ᶜ, w b)

private theorem removed_mass (C : Coordinates) (hw : Integrable w volume)
    (hc : ContinuousAt w C.β₀) :
    ∀ᶠ R : ℝ in atTop, (∫ β in ball C.β₀ (1/R^2), w β) ≤
      2 * (w C.β₀ + 1) / R^2 ∧ 2 * (w C.β₀ + 1) / R^2 < 1 := by
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gt_mem_nhds (lt_add_one (w C.β₀))))
  have ht : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop two_ne_zero
  filter_upwards [(ht.const_div_atTop 1).eventually (gt_mem_nhds hr),
      (ht.const_div_atTop (2 * (w C.β₀ + 1))).eventually (gt_mem_nhds zero_lt_one)]
    with R hR h
  refine ⟨?_, h⟩
  have hi : IntegrableOn (fun _ => w C.β₀+1) (ball C.β₀ (1/R^2)) volume := integrableOn_const
  have hb := setIntegral_mono_on hw.integrableOn hi measurableSet_ball
    (fun _ hx => (hu (mem_ball.mp (ball_subset_ball hR.le hx))).le)
  rw [setIntegral_const,Real.volume_real_ball (by positivity),smul_eq_mul] at hb
  convert hb using 1
  ring

private theorem trim_integral {s : Set ℝ} (hs : MeasurableSet s)
    (hw : Integrable w volume) (hn : ∀ x, 0 ≤ w x) (hi : (∫ x, w x) = 1)
    (hp : 0 < ∫ x in sᶜ, w x) {A : ℝ → ℝ} (hm : Measurable A)
    (hb : ∀ x, A x ∈ Icc (0:ℝ) 1) :
    |(∫ x, A x * (sᶜ.indicator w x / (∫ b in sᶜ, w b))) -
      (∫ x, A x * w x)| ≤ ∫ x in s, w x := by
  let G := fun x => A x * w x
  have hg : Integrable G volume := by
    apply hw.bdd_mul (c := 1) hm.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2
  have hu (U : Set ℝ) : (∫ x in U, G x) ≤ ∫ x in U, w x :=
    integral_mono hg.restrict hw.restrict (fun x => mul_le_of_le_one_left (hn x) (hb x).2)
  have hl (U : Set ℝ) : 0 ≤ (∫ x in U, G x) :=
    integral_nonneg (fun x => mul_nonneg (hb x).1 (hn x))
  have h1 := integral_add_compl hs hw
  rw [hi] at h1
  have h2 := integral_add_compl hs hg
  have he (x) : A x * (sᶜ.indicator w x / (∫ b in sᶜ, w b)) =
      sᶜ.indicator G x / (∫ b in sᶜ, w b) := by
    rw [← mul_div_assoc]
    simp [Set.indicator,G,mul_ite]
  simp_rw [he]
  rw [integral_div,integral_indicator hs.compl]
  let v := (∫ x in sᶜ, G x) / (∫ b in sᶜ, w b)
  have hv : v ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hl sᶜ) hp.le,(div_le_one hp).mpr (hu sᶜ)⟩
  have eq : v * (∫ b in sᶜ, w b) = ∫ x in sᶜ, G x := div_mul_cancel₀ _ hp.ne'
  have h0 : 0 ≤ ∫ x in s, w x := integral_nonneg hn
  change |v - ∫ x, G x| ≤ _
  rw [abs_le]
  have hx := congrArg (v * ·) h1
  rw [mul_add,eq,mul_one] at hx
  constructor
  · linarith only [hu s,hx,h2,mul_nonneg hv.1 h0]
  · linarith only [hl s,hx,h2,mul_le_of_le_one_left h0 hv.2]

/-- Discussion following `prop:firstorder`. Conditioning the coefficient
weights to stay at least `R⁻²` from the null changes WAP by at most a
constant times `R⁻²`, uniformly over all tests, including varying tests. -/
theorem trim_wap (C : Coordinates) (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ b, w b) = 1) (hc : ContinuousAt w C.β₀) :
    ∀ᶠ R : ℝ in atTop, Measurable (trimDensity C w R) ∧
      (∀ β, 0 ≤ trimDensity C w R β) ∧
      (∫ β, trimDensity C w R β) = 1 ∧
      (∀ β, |β-C.β₀| < 1/R^2 → trimDensity C w R β = 0) ∧
      ∀ {k : ℕ} (ψ : Test (Columns k)),
        |fixedWAP C (trimDensity C w R) ψ R - fixedWAP C w ψ R| ≤
          2 * (w C.β₀ + 1) / R^2 := by
  have hI : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  filter_upwards [removed_mass C hI hc] with R hr
  let s := ball C.β₀ (1/R^2)
  have hs : MeasurableSet s := measurableSet_ball
  have h₀ : (∫ b in s, w b) < 1 := hr.1.trans_lt hr.2
  have hp : 0 < (∫ b in sᶜ, w b) := by linarith [integral_add_compl hs hI]
  have h1 : (∫ β, trimDensity C w R β) = 1 := by
    unfold trimDensity
    rw [integral_div,integral_indicator hs.compl,div_self hp.ne']
  refine ⟨(hw.indicator hs.compl).div_const _,fun β =>
    div_nonneg (indicator_nonneg (fun b _ => hn b) β) hp.le,h1,?_,?_⟩
  · intro β hβ
    have hb : β ∈ s := mem_ball.mpr (by rwa [Real.dist_eq])
    unfold trimDensity
    rw [indicator_of_notMem (not_not.mpr hb : β ∉ sᶜ),zero_div]
  · intro k ψ
    have h := trim_integral hs hI hn hi hp
      ((profile_meas ψ R).comp (coefficient_continuous C).measurable)
      (fun _ => avgMiss_mem _ _)
    change |averageError C (trimDensity C w R) ψ R - averageError C w ψ R| ≤ _ at h
    rw [error_eq C h1,error_eq C hi,sub_sub_sub_cancel_left,abs_sub_comm] at h
    exact h.trans hr.1

end CLRT.FirstOrder
