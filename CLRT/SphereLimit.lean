module

public import CLRT.SphericalSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Concentration under exponential tilting of a spherical coordinate

In the proof of `eq:gaussian-transform`, estimates at bounded complex
displacements follow from an exponential comparison of spherical caps.
The dimension k and the coordinate j are fixed throughout.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology

namespace CLRT.SphereLimit
open CLRT.Conditional (gaussian)

variable {k : ℕ}

private theorem coord_bound (j : Fin k) :
    ∀ᵐ u ∂directions k, |u j| ≤ 1 := by
  filter_upwards [directions_unit j] with u hu
  have he : (u j) ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => u i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hu
  nlinarith [sq_abs (u j)]

private theorem full_support (k : ℕ) :
    (gaussian (0 : Fin k → ℝ)).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro U hU hne hμ
    obtain ⟨x, hx⟩ := hne
    exact (volume.measure_pos_of_mem_nhds (hU.mem_nhds hx)).ne'
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero hμ)
  change (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).IsOpenPosMeasure
  infer_instance

/-- Every cap adjacent to the pole j has positive probability under
the actual spherical law of `sec:dual`. -/
theorem cap_pos (j : Fin k) {r : ℝ} (hr : r < 1) :
    0 < (directions k).real {u | r < u j} := by
  have : (gaussian (0 : Fin k → ℝ)).IsOpenPosMeasure := full_support _
  let e := (Pi.single j 1 : Fin k → ℝ)
  have he : colSq e = 1 := by simp [e, colSq, Pi.single_apply, ite_pow]
  have hdir : ContinuousAt direction e := by
    have hc : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
    exact (hc.sqrt.continuousAt.inv₀ (by simp [he])).smul continuousAt_id
  have hs : direction e j = 1 := by simp [direction, he, e]
  have hm : MeasurableSet {u : Fin k → ℝ | r < u j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [directions, Measure.map_apply direction_measurable hm]
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds _ (x := e)
  exact hdir ((isOpen_lt continuous_const (continuous_apply j)).mem_nhds
    (show r < direction e j by rwa [hs]))

private theorem real_integrable (j : Fin k) (t : ℝ) :
    Integrable (fun u => Real.exp (t * u j)) (directions k) := by
  have hm : Measurable (fun u : Fin k → ℝ => Real.exp (t * u j)) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp |t|) ?_
  filter_upwards [coord_bound j] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) hu))

private theorem cap_lower (j : Fin k) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (directions k).real {u | r < u j} * Real.exp (t * r) ≤ sphereF j (t ^ 2) := by
  have hm : MeasurableSet {u : Fin k → ℝ | r < u j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [sphereF, Real.sqrt_sq ht, ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _).integrableOn
    (real_integrable j t).integrableOn hm (fun u hu => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hu) ht))).trans
        (setIntegral_le_integral (real_integrable j t)
          (ae_of_all _ (fun _ => (Real.exp_pos _).le)))

private theorem inferior_exponent (j : Fin k) {r : ℝ} (hr : r < 1) :
    Tendsto (fun t => Real.exp (t * r) / sphereF j (t ^ 2)) atTop (𝓝 0) := by
  obtain ⟨p, hrp, hp⟩ := exists_between hr
  let m := (directions k).real {u | p < u j}
  have hm : 0 < m := cap_pos j hp
  have ht : Tendsto (fun t => Real.exp ((r - p) * t) / m) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hrp))).div_const m
    simpa only [Function.comp_def, id_eq, zero_div] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun _ =>
      div_nonneg (Real.exp_pos _).le (sphereF_pos j (sq_nonneg _)).le)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
    calc
      _ ≤ Real.exp (t * r) / (m * Real.exp (t * p)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hm (Real.exp_pos _))
          (cap_lower j p h)
      _ = _ := by
        rw [show (r - p) * t = t * r - t * p by ring, Real.exp_sub]
        field_simp

/-- Mean distance of the tilted coordinate from one, used in the
proof of `eq:gaussian-transform`. -/
def deficit (j : Fin k) (t : ℝ) : ℝ :=
  (∫ u, Real.exp (t * u j) * (1 - u j) ∂directions k) / sphereF j (t ^ 2)

private theorem deficit_integrable (j : Fin k) (t : ℝ) :
    Integrable (fun u => Real.exp (t * u j) * (1 - u j)) (directions k) := by
  apply (real_integrable j t).mul_bdd (c := 2)
    (measurable_const.sub (measurable_pi_apply j)).aestronglyMeasurable
  filter_upwards [coord_bound j] with u hu
  rw [Real.norm_eq_abs]
  change |1 - u j| ≤ 2
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2])

private theorem deficit_bound (j : Fin k) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    deficit j t ≤ ε + 2 * (Real.exp (t * (1 - ε)) / sphereF j (t ^ 2)) := by
  have h :
      (∫ u, Real.exp (t * u j) * (1 - u j) ∂directions k) ≤
        ∫ u, ε * Real.exp (t * u j) + 2 * Real.exp (t * (1 - ε)) ∂directions k := by
    apply integral_mono_ae (deficit_integrable j t)
      (((real_integrable j t).const_mul ε).add (integrable_const _))
    filter_upwards [coord_bound j] with u hu
    change Real.exp (t * u j) * (1 - u j) ≤
      ε * Real.exp (t * u j) + 2 * Real.exp (t * (1 - ε))
    rcases le_total (1 - ε) (u j) with h₁ | h₁
    · linarith only [mul_le_mul_of_nonneg_left
        (show 1 - u j ≤ ε by linarith only [h₁]) (Real.exp_pos (t * u j)).le,
        Real.exp_pos (t * (1 - ε))]
    · have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ ht)
      have h₃ : 1 - u j ≤ 2 := by linarith only [(abs_le.mp hu).1]
      linarith only [mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (t * u j)).le,
        h₂, mul_pos he (Real.exp_pos (t * u j))]
  rw [integral_add ((real_integrable j t).const_mul ε) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  have hF : (∫ u, Real.exp (t * u j) ∂directions k) = sphereF j (t ^ 2) := by
    rw [sphereF, Real.sqrt_sq ht]
  rw [hF] at h
  have hp := sphereF_pos j (sq_nonneg t)
  rw [deficit, div_le_iff₀ hp, add_mul, mul_assoc 2, div_mul_cancel₀ _ hp.ne']
  exact h

/-- Under tilting by exp(t Uⱼ) the coordinate converges to one in mean
absolute distance, as used in the proof of `eq:gaussian-transform`. -/
theorem concentration (j : Fin k) : Tendsto (deficit j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε he => ?_⟩
  · apply Eventually.of_forall
    intro t
    apply ha.trans_le
    refine div_nonneg (integral_nonneg_of_ae ?_) (sphereF_pos j (sq_nonneg _)).le
    filter_upwards [coord_bound j] with u hu
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (abs_le.mp hu).2)
  · have h := inferior_exponent j (sub_lt_self (1 : ℝ) (half_pos he))
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      h.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith))] with t ht hε
    apply (deficit_bound j ht (half_pos he)).trans_lt
    change Real.exp (t * (1 - ε / 2)) / sphereF j (t ^ 2) < ε / 4 at hε
    linarith

private def transform (j : Fin k) (z : ℂ) : ℂ :=
  ∫ u, Complex.exp (z * (u j : ℂ)) ∂directions k

private theorem cint (j : Fin k) (z : ℂ) :
    Integrable (fun u => Complex.exp (z * (u j : ℂ))) (directions k) := by
  have hm : Measurable (fun u : Fin k → ℝ => Complex.exp (z * (u j : ℂ))) := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp ‖z‖) ?_
  filter_upwards [coord_bound j] with u hu
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.exp_le_exp]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

private theorem transform_deriv (j : Fin k) (z₀ : ℂ) :
    HasDerivAt (transform j)
      (∫ u, Complex.exp (z₀ * (u j : ℂ)) * (u j : ℂ) ∂directions k) z₀ := by
  let F := fun (z : ℂ) (u : Fin k → ℝ) => Complex.exp (z * (u j : ℂ))
  let G := fun (z : ℂ) (u : Fin k → ℝ) => F z u * (u j : ℂ)
  have hm : Measurable (G z₀) := by unfold G F; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (cint j z).aestronglyMeasurable)
    (cint j z₀) hm.aestronglyMeasurable ?_
    (integrable_const (Real.exp (‖z₀‖ + 1))) ?_).2
  · filter_upwards [coord_bound j] with u hu
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    unfold G F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    apply (Complex.norm_exp_le_exp_norm _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.exp_le_exp]
    apply (mul_le_of_le_one_right (norm_nonneg _) hu).trans
    linarith only [norm_sub_norm_le z z₀, hz]
  · exact ae_of_all _ fun u z _ => by
      simpa only [Function.comp_def, one_mul] using
        ((Complex.hasDerivAt_exp _).comp z ((hasDerivAt_id' z).mul_const (u j : ℂ)))

/-- The spherical series evaluated at a complex square is the integral
of the complex exponential. This extends the real identity in `eq:Fseries`. -/
theorem complexIntegral (j : Fin k) (z : ℂ) :
    sphereEntire k (z ^ 2) =
      ∫ u, Complex.exp (z * (u j : ℂ)) ∂directions k := by
  let g := fun w : ℂ => sphereEntire k (w ^ 2)
  have hg : Differentiable ℂ g := by
    have h : Differentiable ℂ (sphereEntire k) :=
      fun w => (sphereEntire_hasDerivAt j w).differentiableAt
    exact h.comp (differentiable_id.pow 2)
  have hf : Differentiable ℂ (transform j) := fun w => (transform_deriv j w).differentiableAt
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have he : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), g w = transform j w := by
    intro hne
    obtain ⟨x, hx, h⟩ := ((ht.eventually hne).and self_mem_nhdsWithin).exists
    apply hx
    change sphereEntire k ((x : ℂ) ^ 2) = _
    rw [← Complex.ofReal_pow, sphereEntire_real j (sq_nonneg x), sphereF,
      Real.sqrt_sq (le_of_lt h), ← integral_complex_ofReal]
    simp only [transform, Complex.ofReal_exp, Complex.ofReal_mul]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun w _ => hg.analyticAt w)
    (fun w _ => hf.analyticAt w) isPreconnected_univ (mem_univ 0) he (mem_univ z)

private def lip (M : ℝ) : ℝ := Real.exp M * M * Real.exp (M * 2)

private theorem lip_bound {M x : ℝ} {z : ℂ} (hx : |x| ≤ 1) (hz : ‖z‖ ≤ M) :
    ‖Complex.exp (z * (x : ℂ)) - Complex.exp z‖ ≤ lip M * (1 - x) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans hz
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.mpr (abs_le.mp hx).2
  have hx₂ : 1 - x ≤ 2 := by linarith only [(abs_le.mp hx).1]
  let w := z * ((x : ℂ) - 1)
  have hw : ‖w‖ ≤ M * (1 - x) := by
    unfold w
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hx₁]
    exact mul_le_mul_of_nonneg_right hz hx₁
  have he : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  rw [show z * (x : ℂ) = z + w by unfold w; ring,
    Complex.exp_add, ← mul_sub_one, norm_mul]
  calc
    _ ≤ Real.exp M * (M * (1 - x) * Real.exp (M * 2)) := by
      apply mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr hz)) _ (norm_nonneg _) (Real.exp_pos _).le
      exact he.trans (mul_le_mul hw (Real.exp_le_exp.mpr (hw.trans
        (mul_le_mul_of_nonneg_left hx₂ hm))) (Real.exp_pos _).le (mul_nonneg hm hx₁))
    _ = _ := by unfold lip; ring

private theorem displacement_bound (j : Fin k) {t M : ℝ} {z : ℂ} (ht : 0 ≤ t)
    (hz : ‖z‖ ≤ M) :
    ‖sphereEntire k (((t : ℂ) + z) ^ 2) / sphereEntire k ((t : ℂ) ^ 2) - Complex.exp z‖ ≤
      lip M * deficit j t := by
  have hp := sphereF_pos j (sq_nonneg t)
  rw [← Complex.ofReal_pow t, sphereEntire_real j (sq_nonneg t),
    div_sub' (Complex.ofReal_ne_zero.mpr hp.ne'), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hp.le, deficit, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  have hd : (sphereF j (t ^ 2) : ℂ) =
      ∫ u, Complex.exp ((t : ℂ) * (u j : ℂ)) ∂directions k := by
    rw [sphereF, Real.sqrt_sq ht, ← integral_complex_ofReal]
    simp only [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [complexIntegral j, hd, ← integral_mul_const, ← integral_sub
    (cint j _) ((cint j _).mul_const _), ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((deficit_integrable j t).const_mul (lip M))
  filter_upwards [coord_bound j] with u hu
  change ‖Complex.exp (((t : ℂ) + z) * (u j : ℂ)) -
    Complex.exp ((t : ℂ) * (u j : ℂ)) * Complex.exp z‖ ≤
    lip M * (Real.exp (t * u j) * (1 - u j))
  rw [add_mul, Complex.exp_add, ← mul_sub, norm_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_left_comm (lip M)]
  exact mul_le_mul_of_nonneg_left (lip_bound hu hz) (Real.exp_pos _).le

/-- The bounded complex displacement limit used in the proof of
`eq:gaussian-transform`, uniformly on any closed disk about zero. -/
theorem displacement (j : Fin k) (M : ℝ) :
    TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) =>
      sphereEntire k (((t : ℂ) + z) ^ 2) / sphereEntire k ((t : ℂ) ^ 2))
      Complex.exp atTop (closedBall 0 M) := by
  have h := (concentration j).const_mul (lip M)
  rw [mul_zero] at h
  refine tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), h.eventually (gt_mem_nhds he)] with t ht hε
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  rw [dist_comm, dist_eq_norm]
  exact (displacement_bound j ht hz).trans_lt hε

private theorem tilted_derivative (j : Fin k) {t : ℝ} (ht : 0 < t) :
    deriv (sphereF j) (t ^ 2) * (2 * t) =
      ∫ u, Real.exp (t * u j) * u j ∂directions k := by
  let i : Fin (k + 2) := ⟨0, by omega⟩
  have h := (sphereEntire_hasDerivAt j ((t : ℂ) ^ 2)).comp (t : ℂ)
    ((hasDerivAt_id' (t : ℂ)).fun_pow 2)
  have he : sphereEntire k ∘ (fun x : ℂ => x ^ 2) = transform j := by
    funext x
    exact complexIntegral j x
  rw [he] at h
  have hd := h.unique (transform_deriv j _)
  rw [(sphereF_hasDerivAt j i (sq_pos_of_pos ht)).deriv]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  rw [← Complex.ofReal_pow t, sphereEntire_real i (sq_nonneg t)] at hd
  push_cast
  simpa using hd

/-- The normalized logarithmic derivative appearing in the proof
of `eq:gaussian-transform` tends to one. -/
theorem derivative_limit (j : Fin k) :
    Tendsto (fun t : ℝ => deriv (sphereF j) (t ^ 2) * (2 * t) / sphereF j (t ^ 2))
      atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (concentration j)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hi : Integrable (fun u => Real.exp (t * u j) * u j) (directions k) := by
    apply (real_integrable j t).mul_bdd (c := 1) (measurable_pi_apply j).aestronglyMeasurable
    filter_upwards [coord_bound j] with u hu
    exact hu
  have hp := sphereF_pos j (sq_nonneg t)
  have hF : (∫ u, Real.exp (t * u j) ∂directions k) = sphereF j (t ^ 2) := by
    rw [sphereF, Real.sqrt_sq ht.le]
  simp only [deficit, mul_sub, mul_one]
  rw [integral_sub (real_integrable j t) hi, hF, sub_div, div_self hp.ne',
    sub_sub_cancel, tilted_derivative j ht]

/-- The equivalent F(t²)/F′(t²) ∼ 2t from the proof of
`eq:gaussian-transform`. -/
theorem ratio_equivalent (j : Fin k) :
    Asymptotics.IsEquivalent atTop
      (fun t : ℝ => sphereF j (t ^ 2) / deriv (sphereF j) (t ^ 2))
      (fun t : ℝ => 2 * t) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (derivative_limit j).inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr (fun t => by simp [div_mul_eq_div_div])

end CLRT.SphereLimit

end
