module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibration by two independent auxiliary variables

Appendix `sec:calproof`. The arguments below use the CDF of the first
auxiliary draw and the law of the second. The regularity conditions on each
are explicit. They do not impose any shape condition on the calibrated cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace CLRT.Calibration

/-- Appendix `sec:calproof`. F is the CDF of the first auxiliary draw.
The nonnegative second draw has distribution ν with positive mass arbitrarily
close to zero on the right. -/
structure Law (ν : Measure ℝ) where
  F : ℝ → ℝ
  continuous : Continuous F
  zero : ∀ {x}, x ≤ 0 → F x = 0
  strict : StrictMonoOn F (Ici 0)
  tail : Tendsto F atTop (𝓝 1)
  nonneg : ∀ᵐ d ∂ν, 0 ≤ d
  mass : ∀ {x : ℝ}, 0 < x → 0 < ν (Ioo 0 x)

variable {ν : Measure ℝ} (P : Law ν)

/-- Appendix `sec:calproof`. Integrating out the first draw in
P(Y₁/c + Y₂/X ≤ 1) gives the conditional CDF integral. -/
def M (c X : ℝ) : ℝ := ∫ d, P.F (c * (1 - d/X)) ∂ν

private theorem F_monotone : Monotone P.F := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact P.strict.monotoneOn ha (ha.trans hab) hab
  rw [P.zero (not_le.mp ha).le]
  rcases le_total b 0 with hb | hb
  · rw [P.zero hb]
  · exact (P.zero le_rfl).symm.le.trans
      (P.strict.monotoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hb hb)

private theorem F_nonneg (x : ℝ) : 0 ≤ P.F x := by
  rcases le_total x 0 with hx | hx
  · rw [P.zero hx]
  · exact (P.zero le_rfl).symm.le.trans (F_monotone P hx)

private theorem F_norm (x : ℝ) : ‖P.F x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg P x)]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds P.tail
    ((eventually_ge_atTop x).mono fun _ hy => F_monotone P hy)

private theorem F_meas (c X : ℝ) :
    AEStronglyMeasurable (fun d => P.F (c * (1 - d/X))) ν := by
  have h : Continuous (fun d : ℝ => c * (1 - d/X)) := by fun_prop
  exact (P.continuous.comp h).aestronglyMeasurable

variable [IsProbabilityMeasure ν]

private theorem F_integrable (c X : ℝ) :
    Integrable (fun d => P.F (c * (1 - d/X))) ν :=
  (integrable_const 1).mono' (F_meas P c X) (Eventually.of_forall fun _ => F_norm P _)

include P in
omit [IsProbabilityMeasure ν] in
private theorem strict_integrals {f g : ℝ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    {X : ℝ} (hX : 0 < X) (hle : ∀ d : ℝ, 0 ≤ d → f d ≤ g d)
    (hlt : ∀ d ∈ Ioo (0 : ℝ) X, f d < g d) :
    (∫ d, f d ∂ν) < ∫ d, g d ∂ν := by
  have hnonneg : 0 ≤ᵐ[ν] (fun d => g d - f d) :=
    P.nonneg.mono fun d hd => sub_nonneg.mpr (hle d hd)
  have hpos : 0 < ∫ d, g d - f d ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg (hg.sub hf)).mpr
    apply (P.mass hX).trans_le
    exact measure_mono (fun d hd => (sub_pos.mpr (hlt d hd)).ne')
  rw [integral_sub hg hf] at hpos
  exact sub_pos.mp hpos

/-- Appendix `sec:calproof`. M increases strictly in its first argument. -/
theorem strict_first {X : ℝ} (hX : 0 < X) : StrictMonoOn (fun c => M P c X) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  refine strict_integrals P (F_integrable P a X) (F_integrable P b X) hX ?_ ?_
  · intro d _
    rcases le_total d X with hd | hd
    · exact F_monotone P
        (mul_le_mul_of_nonneg_right hab.le (sub_nonneg.mpr ((div_le_one hX).mpr hd)))
    · have h := sub_nonpos.mpr ((one_le_div hX).mpr hd)
      rw [P.zero (mul_nonpos_of_nonneg_of_nonpos ha.le h),
        P.zero (mul_nonpos_of_nonneg_of_nonpos hb.le h)]
  · intro d hd
    have hp := sub_pos.mpr ((div_lt_one hX).mpr hd.2)
    exact P.strict (mul_pos ha hp).le (mul_pos hb hp).le (mul_lt_mul_of_pos_right hab hp)

/-- Appendix `sec:calproof`. M increases strictly in its second argument. -/
theorem strict_second {c : ℝ} (hc : 0 < c) : StrictMonoOn (M P c) (Ioi 0) := by
  intro X hX Y hY hXY
  change 0 < X at hX
  change 0 < Y at hY
  refine strict_integrals P (F_integrable P c X) (F_integrable P c Y) hX ?_ ?_
  · intro d hd
    exact F_monotone P (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_left hd hX hXY.le) _) hc.le)
  · intro d hd
    have h₁ := sub_pos.mpr ((div_lt_one hX).mpr hd.2)
    have h₂ := sub_pos.mpr ((div_lt_one hY).mpr (hd.2.trans hXY))
    have h₃ := div_lt_div_of_pos_left hd.1 hX hXY
    exact P.strict (mul_pos hc h₁).le (mul_pos hc h₂).le
      (mul_lt_mul_of_pos_left (sub_lt_sub_left h₃ 1) hc)

/-- Appendix `sec:calproof`. A finite second axis yields a strict
shortfall from the first marginal CDF. -/
theorem below_marginal {c X : ℝ} (hc : 0 < c) (hX : 0 < X) : M P c X < P.F c := by
  have h : (∫ d, P.F (c * (1 - d/X)) ∂ν) < ∫ _ : ℝ, P.F c ∂ν := by
    refine strict_integrals P (F_integrable P c X) (integrable_const _) hX ?_ ?_
    · intro d hd
      exact F_monotone P (mul_le_of_le_one_right hc.le
        (sub_le_self _ (div_nonneg hd hX.le)))
    · intro d hd
      have h₁ := sub_pos.mpr ((div_lt_one hX).mpr hd.2)
      apply P.strict (mul_pos hc h₁).le hc.le
      exact mul_lt_of_lt_one_right hc (sub_lt_self _ (div_pos hd.1 hX))
  simpa [M] using h

/-- Appendix `sec:calproof`. Sending X to infinity removes the second
constraint. -/
theorem tendsto_marginal (c : ℝ) : Tendsto (M P c) atTop (𝓝 (P.F c)) := by
  have h : Tendsto (M P c) atTop (𝓝 (∫ _ : ℝ, P.F c ∂ν)) := by
    unfold M
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall (F_meas P c))
      (Eventually.of_forall fun X => Eventually.of_forall fun d => F_norm P _)
      (integrable_const _) (Eventually.of_forall fun d => ?_)
    have ht : Tendsto (fun X : ℝ => c * (1 - d / X)) atTop (𝓝 c) := by
      simpa using (((tendsto_id : Tendsto (fun X : ℝ => X) atTop atTop).const_div_atTop d).const_sub 1).const_mul c
    exact (P.continuous.tendsto c).comp ht
  simpa using h

/-- Appendix `sec:calproof`. Continuity of the calibration probability
on the positive critical-value axis. -/
theorem continuous_calibration {q : ℝ} (hq : 0 ≤ q) :
    ContinuousOn (fun c => M P c (q+c)) (Ioi 0) := by
  unfold M
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun c _ => F_meas P c (q+c))
    (fun c _ => Eventually.of_forall fun d => F_norm P _) (integrable_const _)
    (Eventually.of_forall fun d => ?_)
  have hdiv : ContinuousOn (fun c : ℝ => d / (q+c)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hc => (add_pos_of_nonneg_of_pos hq hc).ne')
  exact P.continuous.comp_continuousOn (continuousOn_id.mul (continuousOn_const.sub hdiv))

/-- Appendix `sec:calproof`. The upper endpoint of M(c,q+c) is one. -/
theorem calibration_top (q : ℝ) : Tendsto (fun c => M P c (q+c)) atTop (𝓝 1) := by
  have h : Tendsto (fun c => M P c (q+c)) atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂ν)) := by
    unfold M
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun c => F_meas P c (q+c))
      (Eventually.of_forall fun c => Eventually.of_forall fun d => F_norm P _)
      (integrable_const _) (Eventually.of_forall fun d => ?_)
    have hX : Tendsto (fun c : ℝ => q+c) atTop atTop :=
      tendsto_atTop_add_const_left _ q tendsto_id
    have ht : Tendsto (fun c : ℝ => 1 - d/(q+c)) atTop (𝓝 1) := by
      simpa using (hX.const_div_atTop d).const_sub 1
    have harg : Tendsto (fun c : ℝ => c * (1 - d/(q+c))) atTop atTop :=
      Tendsto.atTop_mul_pos zero_lt_one tendsto_id ht
    exact P.tail.comp harg
  simpa using h

/-- Appendix `sec:calproof`. The lower endpoint of M(c,q+c) is zero. -/
theorem calibration_zero {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun c => M P c (q+c)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto P.F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (P.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [P.zero le_rfl] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) ht ?_ ?_
  · apply Eventually.of_forall
    intro c
    exact integral_nonneg fun _ => F_nonneg P _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact (below_marginal P hc (add_pos_of_nonneg_of_pos hq hc)).le

/-- Appendix `sec:calproof`. At fixed q the calibration probability is
strictly increasing in the candidate cutoff. -/
theorem strict_calibration {q : ℝ} (hq : 0 ≤ q) :
    StrictMonoOn (fun c => M P c (q+c)) (Ioi 0) := by
  intro a ha b hb hab
  have hX : 0 < q+a := add_pos_of_nonneg_of_pos hq ha
  exact (strict_first P hX ha hb hab).trans
    (strict_second P hb hX (add_pos_of_nonneg_of_pos hq hb) (add_lt_add_right hab q))

/-- Appendix `sec:calproof`. For each 0 < α < 1 and q ≥ 0 the positive
critical value exists and is unique. -/
theorem exists_unique_cutoff {α q : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) :
    ∃! c : ℝ, 0 < c ∧ M P c (q+c) = 1-α := by
  have hl := (calibration_zero P hq).eventually_lt_const (sub_pos.mpr hα.2)
  have hp : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  obtain ⟨a, ha, hla⟩ := (hp.and hl).exists
  have hu := (calibration_top P q).eventually_const_lt (sub_lt_self (1:ℝ) hα.1)
  obtain ⟨b, hab, hub⟩ := ((eventually_gt_atTop a).and hu).exists
  have hsub : Icc a b ⊆ Ioi (0:ℝ) := fun _ hx => ha.trans_le hx.1
  obtain ⟨c, hc, he⟩ := intermediate_value_Ioo hab.le
    ((continuous_calibration P hq).mono hsub) ⟨hla, hub⟩
  have hc0 := ha.trans hc.1
  refine ⟨c, ⟨hc0, he⟩, ?_⟩
  rintro d ⟨hd, he'⟩
  exact (strict_calibration P hq).injOn hd hc0 (he'.trans he.symm)

/-- Appendix `sec:calproof`. The calibrated critical value on its domain;
the value zero outside that domain has no statistical interpretation. -/
def cutoff (α q : ℝ) : ℝ := by
  classical
  exact if h : α ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ q then
    (exists_unique_cutoff P h.1 h.2).exists.choose else 0

/-- Appendix `sec:calproof`. The defining calibration equation. -/
theorem cutoff_spec {α q : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) :
    0 < cutoff P α q ∧ M P (cutoff P α q) (q + cutoff P α q) = 1-α := by
  unfold cutoff
  split
  · exact (exists_unique_cutoff P hα hq).exists.choose_spec
  · rename_i h
    exact (h ⟨hα, hq⟩).elim

/-- Appendix `sec:calproof`. The critical value falls strictly in q. -/
theorem cutoff_strictAnti {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (cutoff P α) (Ici 0) := by
  intro q hq t ht hqt
  obtain ⟨hq₁, hq₂⟩ := cutoff_spec P hα hq
  obtain ⟨ht₁, ht₂⟩ := cutoff_spec P hα ht
  apply ((strict_calibration P ht).lt_iff_lt ht₁ hq₁).mp
  change M P (cutoff P α t) (t + cutoff P α t) <
    M P (cutoff P α q) (t + cutoff P α q)
  rw [ht₂, ← hq₂]
  exact strict_second P hq₁ (add_pos_of_nonneg_of_pos hq hq₁)
    (add_pos_of_nonneg_of_pos ht hq₁) (by linarith only [hqt])

/-- Appendix `sec:calproof`. The second axis X(q) = q+c(q) rises strictly. -/
theorem axis_strictMono {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun q => q + cutoff P α q) (Ici 0) := by
  intro q hq t ht hqt
  obtain ⟨hq₁, hq₂⟩ := cutoff_spec P hα hq
  obtain ⟨ht₁, ht₂⟩ := cutoff_spec P hα ht
  have hX := add_pos_of_nonneg_of_pos hq hq₁
  have hY := add_pos_of_nonneg_of_pos ht ht₁
  apply ((strict_second P ht₁).lt_iff_lt hX hY).mp
  rw [ht₂, ← hq₂]
  exact strict_first P hX ht₁ hq₁ (cutoff_strictAnti P hα hq ht hqt)

/-- Appendix `sec:calproof`. The two monotonicity conclusions give a
global Lipschitz bound without an implicit-function assumption. -/
theorem cutoff_lipschitz {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    LipschitzOnWith 1 (cutoff P α) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq t ht
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total q t with h | h
  · have ha := (cutoff_strictAnti P hα).antitoneOn hq ht h
    have hb : q + cutoff P α q ≤ t + cutoff P α t :=
      (axis_strictMono P hα).monotoneOn hq ht h
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hb]
  · have ha := (cutoff_strictAnti P hα).antitoneOn ht hq h
    have hb : t + cutoff P α t ≤ q + cutoff P α q :=
      (axis_strictMono P hα).monotoneOn ht hq h
    rw [abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hb]

/-- Appendix `sec:plugsize` and `sec:calproof`. At fixed q a larger nominal
index gives a strictly smaller critical value. -/
theorem cutoff_strictAnti_level {q : ℝ} (hq : 0 ≤ q) :
    StrictAntiOn (fun α => cutoff P α q) (Ioo (0:ℝ) 1) := by
  intro α hα β hβ h
  obtain ⟨ha, he⟩ := cutoff_spec P hα hq
  obtain ⟨hb, he'⟩ := cutoff_spec P hβ hq
  apply ((strict_calibration P hq).lt_iff_lt hb ha).mp
  exact he'.trans_lt ((sub_lt_sub_left h 1).trans_eq he.symm)

omit [IsProbabilityMeasure ν] in
/-- Appendix `sec:calproof`. The marginal quantile c_* exists uniquely. -/
theorem exists_unique_marginal {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃! c : ℝ, 0 < c ∧ P.F c = 1-α := by
  have h := P.tail.eventually_const_lt (sub_lt_self (1:ℝ) hα.1)
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and h).exists
  have h₀ : P.F 0 < 1-α := by rw [P.zero le_rfl]; exact sub_pos.mpr hα.2
  obtain ⟨c, hc, he⟩ := intermediate_value_Ioo hb.le P.continuous.continuousOn ⟨h₀, hb'⟩
  exact ⟨c, ⟨hc.1, he⟩, fun _ hd => P.strict.injOn hd.1.le hc.1.le (hd.2.trans he.symm)⟩

/-- Appendix `sec:calproof`. At every finite q ≥ 0, c_* < c(q) ≤ c(0). -/
theorem cutoff_bounds {α q c₀ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q)
    (hc₀ : 0 < c₀) (he : P.F c₀ = 1-α) :
    c₀ < cutoff P α q ∧ cutoff P α q ≤ cutoff P α 0 := by
  obtain ⟨hc, h⟩ := cutoff_spec P hα hq
  refine ⟨(P.strict.lt_iff_lt hc₀.le hc.le).mp ?_,
    (cutoff_strictAnti P hα).antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hq hq⟩
  rw [he, ← h]
  exact below_marginal P hc (add_pos_of_nonneg_of_pos hq hc)

/-- Appendix `sec:calproof`. As q grows without bound, c(q) converges to
the unique marginal quantile c_*. -/
theorem cutoff_limit {α c₀ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hc₀ : 0 < c₀) (he : P.F c₀ = 1-α) :
    Tendsto (cutoff P α) atTop (𝓝 c₀) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    exact ha.trans (cutoff_bounds P hα hq hc₀ he).1
  · intro b hb
    have hb₁ := hc₀.trans hb
    have hb₂ : 1-α < P.F b := he.symm.trans_lt (P.strict hc₀.le hb₁.le hb)
    have ht : Tendsto (fun q : ℝ => M P b (q+b)) atTop (𝓝 (P.F b)) :=
      (tendsto_marginal P b).comp (tendsto_atTop_add_const_right _ b tendsto_id)
    filter_upwards [eventually_ge_atTop (0:ℝ), ht.eventually_const_lt hb₂] with q hq h
    obtain ⟨hc, hcal⟩ := cutoff_spec P hα hq
    exact ((strict_calibration P hq).lt_iff_lt hc hb₁).mp (hcal.trans_lt h)

private theorem path_bound {α q t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖(cutoff P α t, t + cutoff P α t) - (cutoff P α q, q + cutoff P α q)‖ ≤
      2 * ‖t-q‖ := by
  have h := (cutoff_lipschitz P hα).dist_le_mul t ht q hq
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at h
  rw [Prod.norm_def]
  apply max_le
  · change ‖cutoff P α t - cutoff P α q‖ ≤ 2 * ‖t-q‖
    linarith only [h, norm_nonneg (t-q)]
  · change ‖t + cutoff P α t - (q + cutoff P α q)‖ ≤ 2 * ‖t-q‖
    rw [show t + cutoff P α t - (q + cutoff P α q) =
      t-q + (cutoff P α t - cutoff P α q) by ring]
    exact (norm_add_le _ _).trans (by linarith only [h])

private theorem slope_algebra {A B : ℝ} (h : 0 < A+B) (p u t q : ℝ) :
    ‖0 - (A*(p-u) + B*(t+p-(q+u)))‖ =
      (A+B) * ‖p-u - (t-q) • (-B/(A+B))‖ := by
  have he : 0 - (A*(p-u) + B*(t+p-(q+u))) =
      -((A+B) * (p-u - (t-q) • (-B/(A+B)))) := by
    rw [smul_eq_mul]
    field_simp
    ring
  rw [he, norm_neg, norm_mul, Real.norm_of_nonneg h.le]

/-- Appendix `sec:calproof`. A positive differential (A,B) of M gives
c'(q) = −B/(A+B) at positive q. The proof obtains differentiability of
the implicit cutoff from its Lipschitz bound and the first-order remainder. -/
theorem cutoff_derivative {α q A B : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hd : HasFDerivAt (fun p : ℝ × ℝ => M P p.1 p.2) L
      (cutoff P α q, q + cutoff P α q))
    (hL : ∀ a b, L (a,b) = A*a + B*b)
    (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (cutoff P α) (-B/(A+B)) q ∧ -1 < -B/(A+B) ∧ -B/(A+B) < 0 := by
  have hAB := add_pos hA hB
  refine ⟨?_, (lt_div_iff₀ hAB).mpr (by linarith only [hA]),
    div_neg_of_neg_of_pos (neg_neg_of_pos hB) hAB⟩
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hc : ContinuousAt (cutoff P α) q :=
    (cutoff_lipschitz P hα).continuousOn.continuousAt (Ici_mem_nhds hq)
  have hp : ContinuousAt (fun t => (cutoff P α t, t + cutoff P α t)) q :=
    hc.prodMk (continuousAt_id.add hc)
  have hd' := hp.tendsto.eventually
    (hd.isLittleO.def (show 0 < ε*(A+B)/2 by positivity))
  filter_upwards [Ici_mem_nhds hq, hd'] with t ht h
  change ‖M P (cutoff P α t) (t + cutoff P α t) -
      M P (cutoff P α q) (q + cutoff P α q) -
      L (cutoff P α t - cutoff P α q, t + cutoff P α t - (q + cutoff P α q))‖ ≤
    ε*(A+B)/2 * ‖(cutoff P α t, t + cutoff P α t) - (cutoff P α q, q + cutoff P α q)‖ at h
  rw [(cutoff_spec P hα ht).2, (cutoff_spec P hα hq.le).2, sub_self, hL,
    slope_algebra hAB] at h
  apply le_of_mul_le_mul_left _ hAB
  exact (h.trans (mul_le_mul_of_nonneg_left (path_bound P hα hq.le ht)
    (by positivity))).trans (by dsimp; exact le_of_eq (by ring))

/-- Appendix `sec:calproof`. When μ has CDF F and the two draws are
independent, the integral M equals the acceptance probability in
`eq:boundary` exactly. -/
theorem M_eq_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hF : ∀ x, P.F x = μ.real (Iic x)) {c : ℝ} (hc : 0 < c) (X : ℝ) :
    M P c X = (μ.prod ν).real {p : ℝ × ℝ | p.1/c + p.2/X ≤ 1} := by
  let A := {p : ℝ × ℝ | p.1/c + p.2/X ≤ 1}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hs (d : ℝ) : (fun y : ℝ => (y,d)) ⁻¹' A = Iic (c*(1-d/X)) := by
    ext y
    change y/c + d/X ≤ 1 ↔ y ≤ c*(1-d/X)
    rw [← le_sub_iff_add_le, div_le_iff₀' hc]
  rw [measureReal_def, Measure.prod_apply_symm hm,
    ← integral_toReal (measurable_measure_prodMk_right (μ := μ) hm).aemeasurable
      (Eventually.of_forall fun _ => (measure_ne_top _ _).lt_top)]
  unfold M
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  change P.F (c*(1-d/X)) = (μ ((fun y : ℝ => (y,d)) ⁻¹' A)).toReal
  rw [hs, hF, measureReal_def]

/-- Appendix `sec:calproof`. The calibrated rejection probability is
α under the independent auxiliary law for every q ≥ 0. -/
theorem rejection_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hF : ∀ x, P.F x = μ.real (Iic x)) {α q : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) :
    (μ.prod ν).real {p : ℝ × ℝ |
      1 < p.1 / cutoff P α q + p.2 / (q + cutoff P α q)} = α := by
  let c := cutoff P α q
  let A := {p : ℝ × ℝ | p.1/c + p.2/(q+c) ≤ 1}
  have hm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hcomp : {p : ℝ × ℝ | 1 < p.1/c + p.2/(q+c)} = Aᶜ := by
    ext p
    exact (not_le (a := p.1/c + p.2/(q+c)) (b := 1)).symm
  obtain ⟨hc, he⟩ := cutoff_spec P hα hq
  have h : (μ.prod ν).real A = 1-α := (M_eq_probability P hF hc _).symm.trans he
  change (μ.prod ν).real {p : ℝ × ℝ | 1 < p.1/c + p.2/(q+c)} = α
  rw [hcomp, probReal_compl_eq_one_sub hm, h]
  ring

private theorem continuous_axis (c : ℝ) : ContinuousOn (M P c) (Ioi 0) := by
  unfold M
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun X _ => F_meas P c X)
    (fun X _ => Eventually.of_forall fun d => F_norm P _) (integrable_const _)
    (Eventually.of_forall fun d => ?_)
  have h : ContinuousOn (fun X : ℝ => d/X) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hX => ne_of_gt hX
  exact P.continuous.comp_continuousOn
    (continuousOn_const.mul (continuousOn_const.sub h))

/-- Appendix `sec:plugsize`. The known-covariance cutoff is jointly
continuous in the nominal index and q, including q = 0. -/
theorem cutoff_joint_continuous :
    ContinuousOn (fun p : ℝ × ℝ => cutoff P p.1 p.2) (Ioo 0 1 ×ˢ Ici 0) := by
  intro p hp
  let D : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ici 0
  have he : ∀ᶠ z in 𝓝[D] p, z ∈ D := self_mem_nhdsWithin
  have ht : Tendsto (fun z : ℝ × ℝ => 1-z.1) (𝓝[D] p) (𝓝 (1-p.1)) :=
    (continuous_const.sub continuous_fst).continuousWithinAt
  have hM (c : ℝ) (hc : 0 < c) :
      Tendsto (fun z : ℝ × ℝ => M P c (z.2+c)) (𝓝[D] p) (𝓝 (M P c (p.2+c))) := by
    have ha := (continuous_axis P c).continuousAt
      (Ioi_mem_nhds (add_pos_of_nonneg_of_pos hp.2 hc))
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℝ × ℝ => z.2+c)
      (x := p) (s := D) ha (continuous_snd.add continuous_const).continuousWithinAt
  obtain ⟨hc, hcal⟩ := cutoff_spec P hp.1 hp.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : 0 < a
    · have hl : M P a (p.2+a) < 1-p.1 :=
        (strict_calibration P hp.2 h hc ha).trans_eq hcal
      filter_upwards [he, (hM a h).eventually_lt ht hl] with z hz hz'
      obtain ⟨hc', hcal'⟩ := cutoff_spec P hz.1 hz.2
      exact ((strict_calibration P hz.2).lt_iff_lt h hc').mp (hz'.trans_eq hcal'.symm)
    · exact he.mono fun z hz => lt_of_le_of_lt (not_lt.mp h) (cutoff_spec P hz.1 hz.2).1
  · intro b hb
    have h := hc.trans hb
    have hl : 1-p.1 < M P b (p.2+b) :=
      hcal.symm.trans_lt (strict_calibration P hp.2 hc h hb)
    filter_upwards [he, ht.eventually_lt (hM b h) hl] with z hz hz'
    obtain ⟨hc', hcal'⟩ := cutoff_spec P hz.1 hz.2
    exact ((strict_calibration P hz.2).lt_iff_lt hc' h).mp (hcal'.trans_lt hz')

end CLRT.Calibration
