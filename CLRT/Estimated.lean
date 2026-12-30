module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimated covariance

Appendix `sec:plugproof`. The angular argument takes place on [0,1].
The reference law is kept explicit to separate the comparison of integrals
from its probabilistic derivation in the Gaussian experiment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace CLRT.Estimated

/-- Appendix `sec:plugangle`. The larger argument in the rejected pair. -/
def hPlus (r s : ℝ) : ℝ :=
  (Real.sqrt (r*s) + Real.sqrt ((1-r)*(1-s))) ^ 2

/-- Appendix `sec:plugangle`. The smaller argument in the rejected pair. -/
def hMinus (r s : ℝ) : ℝ :=
  (Real.sqrt (r*s) - Real.sqrt ((1-r)*(1-s))) ^ 2

/-- Appendix `sec:plugangle`. Midpoint of the two arguments. -/
def midpointArg (r s : ℝ) : ℝ := 1 - r - (1 - 2*r)*s

/-- Appendix `sec:plugangle`. Sign-averaged response H(s). -/
def angularAverage (F : ℝ → ℝ) (r s : ℝ) : ℝ :=
  (F (hPlus r s) + F (hMinus r s)) / 2

private def orthogonal (r s : ℝ) : ℝ :=
  Real.sqrt ((1-r)*s) - Real.sqrt (r*(1-s))

private theorem hPlus_complement {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    hPlus r s + orthogonal r s ^ 2 = 1 := by
  have hr' := sub_nonneg.mpr hr.2
  have hs' := sub_nonneg.mpr hs.2
  unfold hPlus orthogonal
  rw [Real.sqrt_mul hr.1, Real.sqrt_mul hr', Real.sqrt_mul hr', Real.sqrt_mul hr.1]
  calc
    _ = (Real.sqrt r ^ 2 + Real.sqrt (1-r) ^ 2) *
        (Real.sqrt s ^ 2 + Real.sqrt (1-s) ^ 2) := by ring
    _ = 1 := by
      rw [Real.sq_sqrt hr.1, Real.sq_sqrt hr', Real.sq_sqrt hs.1, Real.sq_sqrt hs']
      ring

private theorem arg_bounds {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    hMinus r s ∈ Icc (0 : ℝ) 1 ∧ hPlus r s ∈ Icc (0 : ℝ) 1 ∧ hMinus r s ≤ hPlus r s := by
  have hle : hMinus r s ≤ hPlus r s := by
    unfold hMinus hPlus
    linarith only [mul_nonneg (Real.sqrt_nonneg (r*s))
      (Real.sqrt_nonneg ((1-r)*(1-s)))]
  have h1 : hPlus r s ≤ 1 :=
    by linarith only [hPlus_complement hr hs, sq_nonneg (orthogonal r s)]
  exact ⟨⟨sq_nonneg _, hle.trans h1⟩, ⟨sq_nonneg _, h1⟩, hle⟩

private theorem arg_sum {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    hPlus r s + hMinus r s = 2 * midpointArg r s := by
  unfold hPlus hMinus midpointArg
  linarith only [Real.sq_sqrt (mul_nonneg hr.1 hs.1),
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2))]

private theorem hPlus_strict {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s < t)
    (ht : t ≤ 1) : hPlus r t < hPlus r s := by
  have hs := hr.trans hrs
  have hr1 : r < 1 := lt_of_lt_of_le (lt_of_le_of_lt hrs hst) ht
  have h₁ : 0 ≤ orthogonal r s :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith only [hrs]))
  have h₂ : orthogonal r s < orthogonal r t := by
    have ha := Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr hr1.le) hs)
      (mul_lt_mul_of_pos_left hst (sub_pos.mpr hr1))
    have hb := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left hst.le 1) hr)
    unfold orthogonal
    linarith only [ha, hb]
  have h₃ := (sq_lt_sq₀ h₁ (h₁.trans h₂.le)).mpr h₂
  have hi : r ∈ Icc (0 : ℝ) 1 := ⟨hr, hr1.le⟩
  linarith only [h₃, hPlus_complement hi (show s ∈ Icc (0 : ℝ) 1 from
    ⟨hs, hst.le.trans ht⟩), hPlus_complement hi (show t ∈ Icc (0 : ℝ) 1 from
    ⟨hs.trans hst.le, ht⟩)]

private theorem average_strict {F : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 1)) (hc : ConvexOn ℝ (Icc 0 1) F)
    {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc' : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (hdc : d ≤ c) (hca : c < a) (hsum : c + d < a + b) :
    F c + F d < F a + F b := by
  rcases le_or_gt d b with h | h
  · exact add_lt_add_of_lt_of_le (hf hc' ha hca) (hf.monotoneOn hd hb h)
  have hbc := h.trans_le hdc
  have hab := sub_pos.mpr (hbc.trans hca)
  let p := (c - b) / (a - b)
  let q := (a - c) / (a - b)
  have hp : 0 ≤ p := (div_pos (sub_pos.mpr hbc) hab).le
  have hq : 0 ≤ q := (div_pos (sub_pos.mpr hca) hab).le
  have hpq : p + q = 1 := by
    unfold p q
    rw [← add_div, show c - b + (a - c) = a - b by ring, div_self hab.ne']
  have hi : p*a + q*b = c := by
    unfold p q
    field_simp
    ring
  have hj : p*b + q*a = a + b - c := by
    unfold p q
    field_simp
    ring
  have h₁ := hc.2 ha hb hp hq hpq
  have h₂ := hc.2 hb ha hp hq hpq
  simp only [smul_eq_mul, hi, hj] at h₁ h₂
  have hj' : a + b - c ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hd.1, hsum], by linarith only [ha.2, hbc]⟩
  have h₃ := hf hd hj' (by linarith only [hsum])
  linarith only [h₁, h₂, h₃, congrArg (fun t : ℝ => t * (F a + F b)) hpq]

/-- Appendix `sec:plugangle`. The average H is strictly decreasing from
r to 1. This follows from strict decrease of both the larger argument and
the sum of the two arguments, without differentiating the square roots. -/
theorem angularAverage_strictAnti {F : ℝ → ℝ} (hf : StrictMonoOn F (Icc 0 1))
    (hc : ConvexOn ℝ (Icc 0 1) F) {r : ℝ} (hr : 0 ≤ r) (hr' : 2*r < 1) :
    StrictAntiOn (angularAverage F r) (Icc r 1) := by
  intro s hs t ht hst
  have hi : r ∈ Icc (0 : ℝ) 1 := ⟨hr, by linarith only [hr, hr']⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hr.trans hs.1, hs.2⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hr.trans ht.1, ht.2⟩
  obtain ⟨hsm, hsp, _⟩ := arg_bounds hi hs'
  obtain ⟨htm, htp, hle⟩ := arg_bounds hi ht'
  unfold angularAverage
  refine div_lt_div_of_pos_right
    (average_strict hf hc hsp hsm htp htm hle (hPlus_strict hr hs.1 hst ht.2) ?_) (by norm_num)
  rw [arg_sum hi ht', arg_sum hi hs']
  unfold midpointArg
  linarith only [mul_lt_mul_of_pos_left hst (sub_pos.mpr hr')]

private theorem hPlus_below_midpoint {r x : ℝ} (hr : 0 ≤ r) (hrx : 16*r < x)
    (hx : x ≤ 1) : hPlus r x < midpointArg r r := by
  have hx0 : 0 < x := by linarith only [hr, hrx]
  have hr1 : r ≤ 1 := by linarith only [hrx, hx]
  have h₁ : Real.sqrt (r*x) < x/4 :=
    (Real.sqrt_lt' (by positivity : 0 < x/4)).mpr
      (by linarith only [mul_lt_mul_of_pos_right hrx hx0])
  have h₂ : Real.sqrt ((1-r)*(1-x)) ≤ 1 := by
    apply (Real.sqrt_le_left zero_le_one).mpr
    rw [one_pow]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr1)
      (show 1 - x ≤ 1 by linarith only [hx0])).trans (by linarith only [hr])
  have h₃ := mul_le_of_le_one_right (Real.sqrt_nonneg (r*x)) h₂
  have h₄ : (1 - 2*r)*(x - r) > x/2 := by
    have h₅ := mul_pos (show 0 < 1/8 - 2*r by linarith only [hrx, hx])
      (show 0 < x-r by linarith only [hr, hrx])
    linarith only [h₅, hrx, hx0]
  unfold hPlus midpointArg
  linarith only [h₁, h₃, h₄, Real.sq_sqrt (mul_nonneg hr hx0.le),
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hx))]

private theorem angularAverage_left {F : ℝ → ℝ} (hf : StrictMonoOn F (Icc 0 1))
    (hc : ConvexOn ℝ (Icc 0 1) F) {r s x : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hrx : 16*r < x) (hx : x ≤ 1) :
    angularAverage F r x < angularAverage F r s := by
  have hr := hs.trans hsr
  have hr' : 2*r < 1 := by linarith only [hr, hrx, hx]
  have hi : r ∈ Icc (0 : ℝ) 1 := ⟨hr, by linarith only [hr, hr']⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hsr.trans hi.2⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hr, hrx], hx⟩
  obtain ⟨hsm, hsp, _⟩ := arg_bounds hi hs'
  obtain ⟨hxm, hxp, hle⟩ := arg_bounds hi hx'
  have hmid : hPlus r x < midpointArg r s := by
    apply (hPlus_below_midpoint hr hrx hx).trans_le
    unfold midpointArg
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsr (sub_nonneg.mpr hr'.le)) _
  have hmean := arg_sum hi hs'
  have hm : midpointArg r s ∈ Icc (0 : ℝ) 1 :=
    ⟨hxp.1.trans hmid.le, by linarith only [hmean, hsm.2, hsp.2]⟩
  have hJ := hc.2 hsp hsm (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hJ
  rw [show (1/2)*hPlus r s + (1/2)*hMinus r s = midpointArg r s by
    linarith only [hmean]] at hJ
  unfold angularAverage
  linarith only [hJ, hf hxp hm hmid, hf.monotoneOn hxm hxp hle]

/-- Appendix `sec:plugangle`, sign comparison in `eq:flagcov`. The product
is strictly negative away from the crossing, including near zero. -/
theorem angular_crossing {F g : ℝ → ℝ} (hf : StrictMonoOn F (Icc 0 1))
    (hc : ConvexOn ℝ (Icc 0 1) F) (hg : StrictMonoOn g (Icc 0 1))
    {r x s : ℝ} (hr : 0 ≤ r) (hrx : 16*r < x) (hx : x ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ x) :
    (angularAverage F r s - angularAverage F r x) * (g s - g x) < 0 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hr, hrx], hx⟩
  have hr' : 2*r < 1 := by linarith only [hr, hrx, hx]
  have hxi : x ∈ Icc r 1 := ⟨by linarith only [hr, hrx], hx⟩
  have hanti := angularAverage_strictAnti hf hc hr hr'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply mul_neg_of_pos_of_neg _ (sub_neg.mpr (hg hs hx' hlt))
    apply sub_pos.mpr
    rcases le_total s r with hsr | hrs
    · exact angularAverage_left hf hc hs.1 hsr hrx hx
    · exact hanti ⟨hrs, hs.2⟩ hxi hlt
  · exact mul_neg_of_neg_of_pos
      (sub_neg.mpr (hanti hxi ⟨hxi.1.trans hgt.le, hs.2⟩ hgt)) (sub_pos.mpr (hg hx' hs hgt))

private theorem angularAverage_continuous {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ContinuousOn (angularAverage F r) (Icc 0 1) := by
  have h₁ : Continuous (hPlus r) := by unfold hPlus; fun_prop
  have h₂ : Continuous (hMinus r) := by unfold hMinus; fun_prop
  have hp := hF.comp h₁.continuousOn (show MapsTo (hPlus r) (Icc 0 1) (Icc 0 1) from
    fun _ hs => (arg_bounds hr hs).2.1)
  have hm := hF.comp h₂.continuousOn (show MapsTo (hMinus r) (Icc 0 1) (Icc 0 1) from
    fun _ hs => (arg_bounds hr hs).1)
  exact (hp.add hm).div_const 2

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem integrable_unit {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1) : Integrable f ν := by
  have hi : IntegrableOn f (Icc 0 1) ν := hc.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

private theorem strict_positive_integral {f : ℝ → ℝ} (hi : Integrable f ν)
    (hf : ∀ᵐ s ∂ν, 0 < f s) : 0 < ∫ s, f s ∂ν := by
  have hn : 0 ≤ᵐ[ν] f := hf.mono fun _ hs => hs.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨_, hp, h0⟩ := (hf.and hz).exists
  exact hp.ne' h0

/-- Appendix `sec:plugangle`. The unique crossing with the mean tilt
is at least the mean argument. For the reference angular law this is 1/N. -/
theorem tilt_crossing {g : ℝ → ℝ} (hg : StrictMonoOn g (Icc 0 1))
    (hc : ConvexOn ℝ (Icc 0 1) g) (hgc : ContinuousOn g (Icc 0 1))
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (∫ s, s ∂ν) 1, g x = (∫ s, g s ∂ν) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, g y = (∫ s, g s ∂ν) → y = x := by
  have hi : Integrable (fun s : ℝ => s) ν := integrable_unit continuousOn_id hν
  have hgi := integrable_unit hgc hν
  have h₀ : 0 ≤ ∫ s, s ∂ν := integral_nonneg_of_ae (hν.mono fun _ hs => hs.1)
  have h₁ : (∫ s, s ∂ν) ≤ 1 := by
    have h := integral_mono_ae hi (integrable_const (1:ℝ)) (hν.mono fun _ hs => hs.2)
    simpa using h
  have hj : g (∫ s, s ∂ν) ≤ ∫ s, g s ∂ν :=
    hc.map_integral_le hgc isClosed_Icc hν hi hgi
  have hu : (∫ s, g s ∂ν) ≤ g 1 := by
    have h := integral_mono_ae hgi (integrable_const (g 1))
      (hν.mono fun _ hs => hg.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2)
    simpa using h
  have hsub : Icc (∫ s, s ∂ν) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h₀ le_rfl
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc h₁ (hgc.mono hsub) ⟨hj, hu⟩
  exact ⟨x, hx, he, fun _ hy h => hg.injOn hy (hsub hx) (h.trans he.symm)⟩

private theorem centered_integral {H g : ℝ → ℝ} (hH : Integrable H ν)
    (hg : Integrable g ν) (hHg : Integrable (fun s => H s * g s) ν)
    {x : ℝ} (hx : g x = ∫ s, g s ∂ν) :
    (∫ s, (H x - H s) * (g s - g x) ∂ν) =
      (∫ s, H s ∂ν) * (∫ s, g s ∂ν) - (∫ s, H s * g s ∂ν) := by
  have h₁ : Integrable (fun s => H x * g s - H x * g x) ν :=
    (hg.const_mul (H x)).sub (integrable_const (H x * g x))
  have h₂ : Integrable (fun s => H s * g s - H s * g x) ν :=
    hHg.sub (hH.mul_const (g x))
  simp_rw [sub_mul (H x), mul_sub (H _)]
  rw [integral_sub h₁ h₂, integral_sub (hg.const_mul (H x)) (integrable_const (H x * g x)),
    integral_sub hHg (hH.mul_const (g x)), integral_const_mul, integral_const,
    integral_mul_const, probReal_univ, one_smul, hx]
  ring

omit [IsProbabilityMeasure ν] in
/-- Equation `eq:flagcov`. The unweighted mean minus the tilted mean
is minus the covariance divided by the mean tilt. -/
theorem flag_covariance_identity (H g : ℝ → ℝ) (h : 0 < ∫ s, g s ∂ν) :
    (∫ s, H s ∂ν) - (∫ s, H s * g s ∂ν) / (∫ s, g s ∂ν) =
      -((∫ s, H s * g s ∂ν) - (∫ s, H s ∂ν) * (∫ s, g s ∂ν)) / (∫ s, g s ∂ν) := by
  field_simp
  ring

/-- Appendix `sec:plugangle`, equation `eq:flagcov`. Conditional on a
positive radius and scale, a positive increasing convex tilt lowers the
mean of the rejected pair. The reference angular distribution ν may be any
atomless probability on [0,1] with 16r below its mean. -/
theorem angular_tilt_gain [NullSingletonClass ν] {F g : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 1)) (hc : ConvexOn ℝ (Icc 0 1) F)
    (hfc : ContinuousOn F (Icc 0 1)) (hg : StrictMonoOn g (Icc 0 1))
    (hgc : ConvexOn ℝ (Icc 0 1) g) (hgt : ContinuousOn g (Icc 0 1))
    (hgp : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s)
    (hν : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hrm : 16*r < ∫ s, s ∂ν) :
    (∫ s, angularAverage F r s * g s ∂ν) / (∫ s, g s ∂ν) <
      (∫ s, angularAverage F r s ∂ν) := by
  obtain ⟨x, hx, he, _⟩ := tilt_crossing hg hgc hgt hν
  have hrx := hrm.trans_le hx.1
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr, by linarith only [hr, hrx, hx.2]⟩
  let H := angularAverage F r
  have hH : ContinuousOn H (Icc 0 1) := angularAverage_continuous hfc hr'
  have hgi := integrable_unit hgt hν
  have hHi := integrable_unit hH hν
  have hHgi : Integrable (fun s => H s * g s) ν := integrable_unit (hH.mul hgt) hν
  have hcenter : Integrable (fun s => (H x - H s) * (g s - g x)) ν :=
    integrable_unit ((continuousOn_const.sub hH).mul (hgt.sub continuousOn_const)) hν
  have hne : ∀ᵐ s ∂ν, s ≠ x := by
    rw [ae_iff]
    simp
  have hpos : 0 < ∫ s, (H x - H s) * (g s - g x) ∂ν := by
    apply strict_positive_integral hcenter
    filter_upwards [hν, hne] with s hs hsx
    have h := angular_crossing hf hc hg hr hrx hx.2 hs hsx
    unfold H
    linarith only [h]
  rw [centered_integral hHi hgi hHgi he] at hpos
  exact (div_lt_iff₀ (strict_positive_integral hgi (hν.mono fun s hs => hgp s hs))).mpr
    (sub_pos.mp hpos)

/-- Appendix `sec:plugangle`. The first axis in the b = 0 case. -/
theorem angularAverage_at_one (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    angularAverage F r 1 = F r := by
  simp only [angularAverage, hPlus, hMinus, sub_self, mul_zero, Real.sqrt_zero,
    add_zero, sub_zero, mul_one, Real.sq_sqrt hr]
  ring

/-- Appendix `sec:plugangle`. On the axis b = 0, a ≠ 0 the angular
gain is strict as long as the reference law gives no mass to 1. -/
theorem angular_axis_gain {F : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 1)) (hc : ConvexOn ℝ (Icc 0 1) F)
    (hfc : ContinuousOn F (Icc 0 1)) (hν : ∀ᵐ s ∂ν, s ∈ Ico (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : 16*r < 1) :
    F r < ∫ s, angularAverage F r s ∂ν := by
  have hi : r ∈ Icc (0 : ℝ) 1 := ⟨hr, by linarith only [hr, hr1]⟩
  have hs : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1 := hν.mono fun _ h => ⟨h.1, h.2.le⟩
  have hH := integrable_unit (angularAverage_continuous hfc hi) hs
  have hpos : 0 < ∫ s, angularAverage F r s - F r ∂ν := by
    apply strict_positive_integral (hH.sub (integrable_const _))
    filter_upwards [hν] with s h
    apply sub_pos.mpr
    rw [← angularAverage_at_one F hr]
    rcases le_total s r with hsr | hrs
    · exact angularAverage_left hf hc h.1 hsr hr1 le_rfl
    · exact angularAverage_strictAnti hf hc hr (by linarith only [hr, hr1])
        ⟨hrs, h.2.le⟩ ⟨hi.2, le_rfl⟩ h.2
  rw [integral_sub hH (integrable_const (F r)), integral_const, probReal_univ,
    one_smul] at hpos
  exact sub_pos.mp hpos

/-- Appendix `sec:plugangle`. The angular tilt with coefficient |a|Dρ/b². -/
def tilt (c s : ℝ) : ℝ := Real.cosh (c * Real.sqrt s)

private theorem tilt_series (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => ((c ^ 2) ^ n / (Nat.factorial (2*n) : ℝ)) * s ^ n)
      (tilt c s) := by
  apply (Real.hasSum_cosh (c * Real.sqrt s)).congr_fun
  intro n
  rw [pow_mul, mul_pow, Real.sq_sqrt hs, mul_pow]
  ring

/-- Appendix `sec:plugangle`. Convexity of the actual tilt follows by
summing the inequalities for its nonnegative power-series terms. -/
theorem tilt_convex (c : ℝ) : ConvexOn ℝ (Icc 0 1) (tilt c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro s hs t ht a b ha hb hab
  simp only [smul_eq_mul]
  have hst := add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1)
  refine hasSum_le ?_ (tilt_series c hst)
    (((tilt_series c hs.1).mul_left a).add ((tilt_series c ht.1).mul_left b))
  intro n
  have h := (convexOn_pow (𝕜 := ℝ) n).2 (x := s) hs.1 (y := t) ht.1 ha hb hab
  simp only [smul_eq_mul] at h
  have hp : 0 ≤ (c ^ 2) ^ n / (Nat.factorial (2*n) : ℝ) :=
    div_nonneg (pow_nonneg (sq_nonneg c) n) (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h hp]

/-- Appendix `sec:plugangle`. Strict comparison for b ≠ 0 and a ≠ 0,
with the manuscript's hyperbolic cosine likelihood tilt. -/
theorem angular_cosh_gain [NullSingletonClass ν] {F : ℝ → ℝ}
    (hf : StrictMonoOn F (Icc 0 1)) (hc : ConvexOn ℝ (Icc 0 1) F)
    (hfc : ContinuousOn F (Icc 0 1)) (hν : ∀ᵐ s ∂ν, s ∈ Icc (0 : ℝ) 1)
    {r a b D ρ : ℝ} (hr : 0 ≤ r) (hrm : 16*r < ∫ s, s ∂ν)
    (ha : a ≠ 0) (hb : b ≠ 0) (hD : 0 < D) (hρ : 0 < ρ) :
    (∫ s, angularAverage F r s * tilt (|a| * D * ρ / b ^ 2) s ∂ν) /
      (∫ s, tilt (|a| * D * ρ / b ^ 2) s ∂ν) < ∫ s, angularAverage F r s ∂ν := by
  have hp : 0 < |a| * D * ρ / b ^ 2 := by positivity
  refine angular_tilt_gain hf hc hfc ?_ (tilt_convex _) ?_
    (fun _ _ => Real.cosh_pos _) hν hr hrm
  · intro x hx y _ hxy
    exact Real.cosh_strictMonoOn (mul_nonneg hp.le (Real.sqrt_nonneg x))
      (mul_nonneg hp.le (Real.sqrt_nonneg y))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.1 hxy) hp)
  · exact (Real.continuous_cosh.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn

/-- Appendix `sec:plugangle`, equation `eq:flagcov`. With a = 0 the
tilt is constant and the weighted mean is unchanged. -/
theorem angular_null_tie (F : ℝ → ℝ) (r : ℝ) :
    (∫ s, angularAverage F r s * tilt 0 s ∂ν) / (∫ s, tilt 0 s ∂ν) =
      ∫ s, angularAverage F r s ∂ν := by
  simp [tilt]

/-- Appendix `sec:gram`. The spectral transform f(t) = mt/(1−t). -/
def spectral (m t : ℝ) : ℝ := m*t/(1-t)

/-- Appendix `sec:plugexchange`. The inverse transform at positive A. -/
def unspectral (m A : ℝ) : ℝ := A/(m+A)

private theorem spectral_root {m t x : ℝ} (ht : t < 1) :
    m*t - x*(1-t) = 0 ↔ x = spectral m t := by
  unfold spectral
  rw [sub_eq_zero, eq_div_iff (sub_pos.mpr ht).ne', eq_comm]

/-- Appendix `sec:gram`. For a projected Gram matrix with entries
(p,z,t) and roots l and u, the zeros of det(mK − x(I−K)) are f(l), f(u).
The two hypotheses are the original trace and determinant identities. -/
theorem generalized_eigenvalues (p z t l u m x : ℝ) (hl : l < 1) (hu : u < 1)
    (htrace : p + t = l + u) (hdet : p*t - z^2 = l*u) :
    (m*p - x*(1-p))*(m*t - x*(1-t)) - ((m+x)*z)^2 = 0 ↔
      x = spectral m l ∨ x = spectral m u := by
  have hf : (m*p - x*(1-p))*(m*t - x*(1-t)) - ((m+x)*z)^2 =
      (m*l - x*(1-l))*(m*u - x*(1-u)) := by
    linarith only [congrArg (fun a : ℝ => (m+x)^2*a) hdet,
      congrArg (fun a : ℝ => x*(m+x)*a) htrace]
  rw [hf, mul_eq_zero, spectral_root hl, spectral_root hu]

/-- Appendix `sec:gram`. Spectral order is preserved for m > 0. -/
theorem spectral_strict {m : ℝ} (hm : 0 < m) : StrictMonoOn (spectral m) (Iio 1) := by
  intro x hx y hy hxy
  unfold spectral
  rw [div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  linarith only [mul_lt_mul_of_pos_left hxy hm]

/-- Appendix `sec:gram`. The projected Gram roots and first diagonal entry
determine the two plug-in statistics by the trace identity. -/
theorem plug_in_coordinates (p l u m q L : ℝ)
    (htrace : spectral m p + q = spectral m l + spectral m u)
    (hL : L = spectral m l - q) :
    L = spectral m p - spectral m u ∧ q = spectral m l - L := by
  constructor <;> linarith only [htrace, hL]

private theorem unspectral_inside {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    unspectral m A ∈ Ioo (0 : ℝ) 1 := by
  exact ⟨div_pos hA (add_pos hm hA),
    (div_lt_one (add_pos hm hA)).mpr (by linarith only [hm])⟩

private theorem spectral_unspectral {m A : ℝ} (hm : 0 < m) (hA : 0 < A) :
    spectral m (unspectral m A) = A := by
  have h₁ := sub_pos.mpr (unspectral_inside hm hA).2
  rw [spectral, div_eq_iff h₁.ne', unspectral]
  field_simp
  ring

private theorem unspectral_strict {m : ℝ} (hm : 0 < m) :
    StrictMonoOn (unspectral m) (Ioi 0) := by
  intro x hx y hy hxy
  unfold unspectral
  rw [div_lt_div_iff₀ (add_pos hm hx) (add_pos hm hy)]
  linarith only [mul_lt_mul_of_pos_left hxy hm]

/-- Appendix `sec:plugexchange`. For f(l)=A, f(u)=A/2, f(p)=A/2+C
the rejected pair has its required first-coordinate weight. -/
theorem exchange_geometry {m A C : ℝ} (hm : 0 < m) (hC : 0 < C) (hA : 2*C < A) :
    let l := unspectral m A
    let u := unspectral m (A/2)
    let p := unspectral m (A/2 + C)
    0 < u ∧ u < p ∧ p < l ∧ l < 1 ∧
    spectral m p - spectral m u = C ∧ spectral m l = A ∧
    (p-u)/(l-u) = 2*C*(m+A)/(A*(m+A/2+C)) := by
  intro l u p
  have h₁ : 0 < A := by linarith only [hC, hA]
  have h₂ : 0 < A/2 := by positivity
  have h₃ := add_pos h₂ hC
  have hup : u < p := unspectral_strict hm h₂ h₃ (by linarith only [hC])
  have hpl : p < l := unspectral_strict hm h₃ h₁ (by linarith only [hA])
  refine ⟨(unspectral_inside hm h₂).1, hup, hpl, (unspectral_inside hm h₁).2,
    ?_, spectral_unspectral hm h₁, ?_⟩
  · unfold p u
    rw [spectral_unspectral hm h₃, spectral_unspectral hm h₂]
    ring
  · rw [div_eq_iff (sub_pos.mpr (hup.trans hpl)).ne']
    unfold p u l unspectral
    field_simp
    ring

/-- Appendix `sec:plugexchange`. The choice A > 64NC puts 16r strictly
below the reference angular mean 1/N. -/
theorem exchange_weight {m A C N : ℝ} (hm : 0 < m) (hC : 0 < C) (hN : 1 ≤ N)
    (hA : 64*N*C < A) :
    let r := (unspectral m (A/2+C) - unspectral m (A/2)) /
      (unspectral m A - unspectral m (A/2))
    0 < r ∧ r < 4*C/A ∧ 16*r < 1/N := by
  intro r
  have hn : 0 < N := by linarith only [hN]
  have h₁ : 0 < A := lt_trans (by positivity) hA
  have h₂ : 2*C < A := by linarith only [hA, hC, mul_le_mul_of_nonneg_right hN hC.le]
  obtain ⟨_, hup, hpl, _, _, _, hr⟩ := exchange_geometry hm hC h₂
  have hpos : 0 < r := div_pos (sub_pos.mpr hup) (sub_pos.mpr (hup.trans hpl))
  have hb : r < 4*C/A := by
    unfold r
    rw [hr, div_lt_div_iff₀ (by positivity) h₁]
    linarith only [mul_pos (mul_pos hC h₁) (show 0 < m + 2*C by positivity)]
  refine ⟨hpos, hb, ?_⟩
  have hc : 16*(4*C/A) < 1/N := by
    rw [← mul_div_assoc, div_lt_div_iff₀ h₁ hn]
    linarith only [hA]
  exact lt_trans (mul_lt_mul_of_pos_left hb (by norm_num)) hc

/-- Appendix `sec:plugone`. At one instrument the smaller projected
Gram root is zero. Writing x = u'X and R = ‖X‖ gives the angular cutoff. -/
theorem plug_one_rejection {m c R x : ℝ} (hm : 0 < m) (hc : 0 < c) (hR : 0 < R)
    (h : x ^ 2 / R ^ 2 < 1) :
    c < spectral m (x ^ 2 / R ^ 2) - spectral m 0 ↔
      R * Real.sqrt (c / (m+c)) < |x| := by
  have hp := div_nonneg hc.le (add_pos hm hc).le
  rw [← sq_lt_sq₀ (mul_nonneg hR.le (Real.sqrt_nonneg _)) (abs_nonneg _),
    mul_pow, Real.sq_sqrt hp, sq_abs, spectral, spectral, mul_zero, zero_div, sub_zero,
    lt_div_iff₀ (sub_pos.mpr h)]
  rw [← mul_div_assoc (R ^ 2) c, div_lt_iff₀ (add_pos hm hc)]
  field_simp
  constructor <;> intro h' <;> linarith only [h']

section Recalibration

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

/-- Section `sec:recalibration`. The size function with nuisance parameter
in a compact space X, such as the compactified first-stage length. -/
def size (p : ℝ → X → ℝ) (γ : ℝ) : ℝ := sSup (p γ '' univ)

omit [Nonempty X] in
/-- Appendix `sec:plugsize`. Joint continuity of null rejection gives
continuity of size after maximizing over the compact nuisance space. -/
theorem size_continuous {p : ℝ → X → ℝ}
    (hp : Continuous (fun z : (Ioo (0:ℝ) 1) × X => p z.1 z.2)) :
    ContinuousOn (size p) (Ioo 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact isCompact_univ.continuous_sSup (f := fun γ : Ioo (0:ℝ) 1 => p γ) hp

private theorem size_max {p : ℝ → X → ℝ}
    (hp : Continuous (fun z : (Ioo (0:ℝ) 1) × X => p z.1 z.2))
    {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    IsGreatest (p γ '' univ) (size p γ) := by
  have hc : Continuous (p γ) :=
    hp.comp (continuous_const (y := (⟨γ,hγ⟩ : Ioo (0:ℝ) 1)) |>.prodMk continuous_id)
  obtain ⟨m, hm⟩ := (isCompact_univ.image hc).exists_isGreatest
    (Set.univ_nonempty.image (p γ))
  unfold size
  rw [hm.csSup_eq]
  exact hm

/-- Appendix `sec:plugsize`. The supremum increases strictly, by
evaluation at a nuisance maximizer for the smaller index. -/
theorem size_strictMono {p : ℝ → X → ℝ}
    (hp : Continuous (fun z : (Ioo (0:ℝ) 1) × X => p z.1 z.2))
    (hstrict : ∀ x, StrictMonoOn (fun γ => p γ x) (Ioo 0 1)) :
    StrictMonoOn (size p) (Ioo 0 1) := by
  intro a ha b hb hab
  obtain ⟨x, _, hx⟩ := (size_max hp ha).1
  rw [← hx]
  exact (hstrict x ha hb hab).trans_le ((size_max hp hb).2 ⟨x, mem_univ _, rfl⟩)

/-- Sections `sec:recalibration` and `sec:plugsize`. A uniform tail bound
vanishing at zero, strict increase and overrejection at α imply existence
and uniqueness of the recalibrated nominal index below α. -/
theorem recalibration_unique {p : ℝ → X → ℝ}
    (hp : Continuous (fun z : (Ioo (0:ℝ) 1) × X => p z.1 z.2))
    (hstrict : ∀ x, StrictMonoOn (fun γ => p γ x) (Ioo 0 1))
    {U : ℝ → ℝ} (hu : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb : ∀ γ ∈ Ioo (0:ℝ) 1, ∀ x, p γ x ≤ U γ)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hover : ∃ x, α < p α x) :
    ∃! γ, γ ∈ Ioo (0:ℝ) α ∧ size p γ = α := by
  obtain ⟨x, hx⟩ := hover
  have hhi : α < size p α :=
    hx.trans_le ((size_max hp hα).2 ⟨x, mem_univ _, rfl⟩)
  have h₁ : ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 < γ := self_mem_nhdsWithin
  have h₂ : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ < α :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα.1)
  obtain ⟨a, ha, ha', haU⟩ := (h₁.and (h₂.and (hu.eventually_lt_const hα.1))).exists
  have hai : a ∈ Ioo (0:ℝ) 1 := ⟨ha, ha'.trans hα.2⟩
  obtain ⟨y, _, hy⟩ := (size_max hp hai).1
  have hlo : size p a < α := hy.symm.trans_lt ((hb a hai y).trans_lt haU)
  obtain ⟨γ, hγ, he⟩ := intermediate_value_Ioo ha'.le
    ((size_continuous hp).mono (Icc_subset_Ioo ha hα.2)) ⟨hlo, hhi⟩
  refine ⟨γ, ⟨⟨ha.trans hγ.1, hγ.2⟩, he⟩, ?_⟩
  rintro δ ⟨hδ, he'⟩
  exact (size_strictMono hp hstrict).injOn ⟨hδ.1, hδ.2.trans hα.2⟩
    ⟨ha.trans hγ.1, hγ.2.trans hα.2⟩ (he'.trans he.symm)

end Recalibration

end CLRT.Estimated
