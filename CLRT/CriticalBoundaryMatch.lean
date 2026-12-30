module

public import CLRT.CriticalBoundaryBounds
public import CLRT.ABCSubtract
public import CLRT.ABCRight
public import CLRT.AngularFlat
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Agreement with the original flatness identity on the integrable side in `eq:ABC`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CLRT.Volterra
namespace CLRT.ABC

variable {V : Set ℂ} {s F : ℂ → ℂ} {w : ℂ → ℕ → ℝ → ℂ}
  {D ν ε v x q c d : ℝ} {z : ℂ}

theorem renorm_of_integrable {a : ℂ} {f : ℝ → ℂ} (hv : 0 < v)
    (ha : -1 < a.re) (hi : IntegrableOn (fun x : ℝ => (x:ℂ)^a * f x) (Ioc (0:ℝ) v)) :
    renorm a v f = (a+1) * ∫ x in Ioc (0:ℝ) v, (x:ℂ)^a * f x := by
  have hn : a+1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at this
    linarith
  have hm := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := v) ha).1
  unfold renorm
  simp_rw [mul_sub ((_:ℂ)^a)]
  rw [integral_sub hi (hm.mul_const _),integral_mul_const,← intervalIntegral.integral_of_le hv.le,
    intervalIntegral.integral_of_le hv.le]
  have he := integral_cpow (a := 0) (b := v) (Or.inl ha)
  rw [intervalIntegral.integral_of_le hv.le,Complex.ofReal_zero,Complex.zero_cpow hn,
    sub_zero] at he
  rw [he]
  field_simp
  ring

private theorem lag_bound (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1)
    (hD : D ≤ 1/4) (hz : z ∈ V) (hl : 3/4 ≤ z.re) (hu : ‖z‖ ≤ 3/2)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ ∈ Ioc (0:ℝ) D, ∀ x ∈ Ioc (0:ℝ) v,
      ‖A s w z ξ x * boundarySlope (z-ξ) q c d x‖ ≤ B := by
  obtain ⟨R,hR,hg⟩ := hw.growth
  obtain ⟨K,hK,hk⟩ := Kummer.amplitude_bound ε v R hv.1 he hR.le
  obtain ⟨M,hM,hm⟩ := angular_diff_bound hK hc hv zero_lt_one
  refine ⟨2*(M*Real.exp (z.re*q/2 + 1*q + d/8)),by positivity,?_⟩
  intro ξ hξ x hx
  obtain ⟨ha,hb⟩ := hk _ _ (h.small z hz).le (fun m => hg z hz m ξ (Ioc_subset_Icc_self hξ))
  have hp : ‖z-(ξ:ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_of_nonneg hξ.1.le];linarith [hξ.2])
  have hl' : 1/2 ≤ (z-ξ).re := by rw [Complex.sub_re,Complex.ofReal_re];linarith [hξ.2]
  obtain ⟨h₂,h₃⟩ := hm _ ha hb _ hp hl' _ _ _ hq ⟨hc,le_rfl⟩ hd
  specialize h₃ x hx
  rw [norm_div,Complex.norm_of_nonneg hx.1.le,div_le_iff₀ hx.1] at h₃
  have h₄ : M * Real.exp ((z-ξ).re*q/2+1*q+d/8) ≤ M * Real.exp (z.re*q/2+1*q+d/8) := by
    rw [Complex.sub_re,Complex.ofReal_re]
    gcongr
    exact sub_le_self _ hξ.1.le
  have h₅ := h₃.trans (mul_le_of_le_one_right (by positivity)
    (hx.2.trans (hv.2.trans (by norm_num : (1/8:ℝ) ≤ 1))))
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h₅.trans h₄) (h₂.trans h₄))

private theorem lag_int (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ≤ 1/4)
    (hz : z ∈ V) (hl : 3/4 ≤ z.re) (hu : ‖z‖ ≤ 3/2) (ho : 0 < (exponent ν z).re)
    (hs : -1 < (s z).re) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Integrable (fun p : ℝ × ℝ => (p.2:ℂ)^(s z) * ((p.1:ℂ)^(exponent ν z-1) *
      A s w z p.1 p.2 * boundarySlope (z-p.1) q c d p.2))
      ((volume.restrict (Ioc 0 D)).prod (volume.restrict (Ioc 0 v))) := by
  obtain ⟨B,hB,hb⟩ := lag_bound h hw hv he hD hz hl hu hq hc hd
  have hp : -1 < (exponent ν z-1).re := by rw [Complex.sub_re,Complex.one_re];linarith
  have hi := ((intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=D) hp).1.mul_prod
    (intervalIntegral.intervalIntegrable_cpow' (a:=0) (b:=v) hs).1).norm.mul_const B
  let g := fun p : ℝ × ℝ => J (z-p.1) q (Y c q d) d p.2 - J (z-p.1) q c 0 p.2
  have hg : Continuous g := by unfold g J;fun_prop
  have hg' : ContinuousOn (fun p : ℝ × ℝ => boundarySlope (z-p.1) q c d p.2)
      (Ioc (0:ℝ) D ×ˢ Ioc (0:ℝ) v) :=
    ((hg.continuousOn (s := Ioc (0:ℝ) D ×ˢ Ioc (0:ℝ) v)).div
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
      (fun _ hp => Complex.ofReal_ne_zero.mpr hp.2.1.ne')).congr
        (fun _ hp => ite_eq_right hp.2.1.ne')
  have ha := (h.A_continuous hw hv.1 he).comp (s := Ioc (0:ℝ) D ×ˢ Ioc (0:ℝ) v)
    (f := fun p : ℝ × ℝ => ((z,p.1),p.2)) (by fun_prop)
    (fun _ hp => ⟨⟨hz,Ioc_subset_Icc_self hp.1⟩,Ioc_subset_Icc_self hp.2⟩)
  apply hi.mono'
  · rw [Measure.prod_restrict]
    have hp := measurableSet_Ioc.prod (α := ℝ) (β := ℝ) (s := Ioc 0 D) (t := Ioc 0 v)
      measurableSet_Ioc
    exact AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
      ((AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
        (ha.aestronglyMeasurable hp)).mul (hg'.aestronglyMeasurable hp))
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hP

    rw [← mul_assoc,← mul_assoc, mul_comm ((p.2:ℂ)^(s z)),mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ hP.1 _ hP.2) (norm_nonneg _)


theorem branch_above (h : CriticalBranch V s) :
    Branch (V ∩ {z | -1 < (s z).re}) s 1 0 := by
  have ht : IsOpen (V ∩ {z | -1 < (s z).re}) :=
    (Complex.continuous_re.comp_continuousOn h.analytic.continuousOn).isOpen_inter_preimage
      h.opened isOpen_Ioi
  refine ⟨ht,?_,h.analytic.mono inter_subset_left,fun z hz => ⟨hz.2,(h.strip z hz.1).2⟩,?_,
    fun z hz => h.small z hz.1,fun t ht => h.real t ht.1⟩
  · simp [scales]
  · intro z hz
    simpa using h.zero z hz.1

theorem renorm_W_match (h : CriticalBranch V s) (hw : Solution V F s w 1 D ν ε)
    (hv : v ∈ Ioc (0:ℝ) (1/8)) (he : v*(1+Real.exp ε)<1) (hD : D ∈ Ioc (0:ℝ) (1/4))
    (hν : 0 < ν) (hb : ∀ z ∈ V, 3/4 ≤ z.re ∧ ‖z‖ ≤ 3/2) (hz : z ∈ V)
    (hs : -1 < (s z).re) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    renorm (s z) v (W s w ν D z q c d) =
    (s z+1) * (mixedJ (s z) z (exponent ν z) (w z) v D q (Y c q d) d -
      mixedJ (s z) z (exponent ν z) (w z) v D q c 0) := by
  let f (ξ x : ℝ) := (x:ℂ)^(s z) * ((ξ:ℂ)^(exponent ν z-1) * A s w z ξ x *
      boundarySlope (z-ξ) q c d x)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 D)).prod (volume.restrict (Ioc 0 v))) :=
    lag_int h hw hv he hD.2 hz (hb z hz).1 (hb z hz).2
      (re_exponent_pos hν (hb z hz).1) hs hq hc hd
  have hi' : IntegrableOn (fun x : ℝ => (x:ℂ)^(s z) * W s w ν D z q c d x) (Ioc 0 v) := by
    refine hi.integral_prod_right.congr (ae_of_all _ ?_)
    intro x
    simp only [Function.uncurry, f, W, integral_const_mul]
  rw [renorm_of_integrable hv.1 hs hi',mixedJ_sub (branch_above h) (hw.restrict inter_subset_left)
    hv.1 he hD.1 (fun z hz => re_exponent_pos hν (hb z hz.1).1) ⟨hz,hs⟩]
  apply congrArg
  simp_rw [W,← integral_const_mul]
  refine (integral_integral_swap hi).symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ξ _
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hn := Complex.ofReal_ne_zero.mpr hx.1.ne'
  dsimp only [f,boundarySlope,factor,A]
  rw [ite_eq_right hx.1.ne', Complex.cpow_sub (s z) _ hn, Complex.cpow_one]
  ring

end CLRT.ABC
