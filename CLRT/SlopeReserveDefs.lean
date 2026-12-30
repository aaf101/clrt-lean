module
public import CLRT.Reserve
public import CLRT.CalDerivativeDensity
import all CLRT.CalDerivativeDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration on the entire residual interval in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeReserve
open FirstOrder
open CalDerivative (density)
open Reserve (K)

variable {n : ℕ} {s u A B m y d a b α t L H c C z : ℝ}


def strip := Icc (1:ℝ) 2

theorem compact_strip : IsCompact strip := isCompact_Icc
theorem meas_strip : MeasurableSet strip := measurableSet_Icc

theorem strip_pos (n : ℕ) : 0 < (chiSqLaw (n+1)).real strip :=
  ENNReal.toReal_pos
    ((chiSqLaw_interval n zero_le_one (by norm_num : (1:ℝ)<2)).trans_le
      (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)

def cdf (x : ℝ) := (chiSqLaw 1).real (Iic x)
theorem cdf_cont : Continuous cdf := (chiCalibration 0).continuous

theorem cdf_mono : Monotone cdf := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem cdf_strict {x y : ℝ} (hy : 0 < y) (h : x < y) : cdf x < cdf y := by
  rcases le_or_gt 0 x with hx|hx
  · exact (chiCalibration 0).strict hx hy.le h
  rw [show cdf x = cdf 0 by unfold cdf; rw [chiSqLaw_cdf_zero hx.le,chiSqLaw_cdf_zero le_rfl]]
  exact (chiCalibration 0).strict le_rfl hy.le hy

def mass (n : ℕ) (s A : ℝ) :=
  ∫ d in strip, cdf (A-s*d) ∂chiSqLaw (n+1)

theorem mass_cont (n : ℕ) : Continuous (fun p : ℝ × ℝ => mass n p.1 p.2) := by
  unfold mass
  exact continuous_parametric_integral_of_continuous
    (f := fun p : ℝ × ℝ => fun d : ℝ => cdf (p.2-p.1*d)) (μ := chiSqLaw (n+1))
    (cdf_cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.2 - p.1.1*p.2) by fun_prop))
    compact_strip

theorem mass_int (n : ℕ) (s A : ℝ) :
    IntegrableOn (fun d => cdf (A-s*d)) strip (chiSqLaw (n+1)) :=
  (cdf_cont.comp (show Continuous (fun d => A-s*d) by fun_prop)).continuousOn.integrableOn_compact
    compact_strip

theorem mass_mono (n : ℕ) {s A u B : ℝ}
    (h : ∀ d ∈ strip, A-s*d ≤ B-u*d) : mass n s A ≤ mass n u B :=
  setIntegral_mono_on (mass_int n s A) (mass_int n u B) meas_strip fun d hd => cdf_mono (h d hd)

theorem mass_strict (n : ℕ) {s A u B : ℝ}
    (h : ∀ d ∈ strip, A-s*d < B-u*d) (hp : ∀ d ∈ strip, 0 < B-u*d) :
    mass n s A < mass n u B := by
  let g := fun d => cdf (B-u*d)-cdf (A-s*d)
  have hg : Continuous g := (cdf_cont.comp (by fun_prop :
    Continuous (fun d => B-u*d))).sub (cdf_cont.comp (by fun_prop : Continuous (fun d => A-s*d)))
  obtain ⟨d₀,h₀,hw⟩ := compact_strip.exists_isMinOn
    (show strip.Nonempty from ⟨1,le_rfl,by norm_num⟩) hg.continuousOn
  have hv : 0 < g d₀ := sub_pos.mpr (cdf_strict (hp _ h₀) (h _ h₀))
  rw [←sub_pos,mass,mass,←integral_sub (mass_int n u B) (mass_int n s A)]
  have hi := setIntegral_mono_on (integrable_const (g d₀))
    ((mass_int n u B).sub (mass_int n s A)) meas_strip (fun d hd => hw hd)
  rw [setIntegral_const,smul_eq_mul] at hi
  exact (mul_pos (strip_pos n) hv).trans_le hi

structure Calibrated (n : ℕ) (m s A : ℝ) : Prop where
  equal : mass n s A = m
  pos : ∀ d ∈ strip, 0 < A-s*d

open scoped Classical in
def intercept (n : ℕ) (m s : ℝ) :=
  if h : ∃ A, Calibrated n m s A then h.choose else 0

theorem Calibrated.unique (h : Calibrated n m s A) (h' : Calibrated n m s B) : A = B := by
  rcases lt_trichotomy A B with hl|he|hg
  · exact absurd (mass_strict n (s:=s) (A:=A) (fun _ _ => by linarith) h'.pos)
      (not_lt_of_ge (h'.equal.trans h.equal.symm).le)
  · exact he
  exact absurd (mass_strict n (s:=s) (A:=B) (fun _ _ => by linarith) h.pos)
    (not_lt_of_ge (h.equal.trans h'.equal.symm).le)

theorem Calibrated.eq (h : Calibrated n m s A) : intercept n m s = A := by
  have he : ∃ A, Calibrated n m s A := ⟨A,h⟩
  rw [intercept,dite_eq_left he]
  exact he.choose_spec.unique h

theorem Calibrated.shift (h : Calibrated n m s A)
    (hpos : ∀ d ∈ strip, 2*|u-s| < A-s*d) :
    Calibrated n m u (intercept n m u) ∧
      |intercept n m u - A| ≤ 2*|u-s| ∧
      (s ≤ u → intercept n m u - A ∈ Icc (u-s) (2*(u-s))) := by
  let x := min (u-s) (2*(u-s))
  let y := max (u-s) (2*(u-s))
  have hc : Continuous (mass n u) :=
    (mass_cont n).comp (continuous_const.prodMk continuous_id)
  have hx : mass n u (A+x) ≤ m := by
    rw [← h.equal]
    apply mass_mono
    intro d hd
    have hl := hd.1
    have hr := hd.2
    rcases le_total s u with hs|hs
    · unfold x; nlinarith [min_le_left (u-s) (2*(u-s))]
    unfold x; nlinarith [min_le_right (u-s) (2*(u-s))]
  have hy : m ≤ mass n u (A+y) := by
    rw [← h.equal]
    apply mass_mono
    intro d hd
    have hl := hd.1
    have hr := hd.2
    rcases le_total s u with hs|hs
    · unfold y; nlinarith [le_max_right (u-s) (2*(u-s))]
    unfold y; nlinarith [le_max_left (u-s) (2*(u-s))]
  obtain ⟨B,hB,hb⟩ := intermediate_value_Icc
    (show A+x ≤ A+y from add_le_add_right min_le_max _)
    hc.continuousOn ⟨hx,hy⟩
  have hA : Calibrated n m u B := by
    refine ⟨hb,fun d hd => ?_⟩
    have h₁ := hpos d hd
    have hl := hd.1
    have hr := hd.2
    have hm := hB.1
    unfold x at hm
    rcases le_total s u with hs|hs
    · rw [min_eq_left (by linarith)] at hm
      rw [abs_of_nonneg (by linarith)] at h₁
      nlinarith
    rw [min_eq_right (by linarith)] at hm
    rw [abs_of_nonpos (by linarith)] at h₁
    nlinarith
  rw [hA.eq]
  obtain ⟨hl,hr⟩ := hB
  unfold x at hl
  unfold y at hr
  rcases le_or_gt s u with hs|hs
  · rw [min_eq_left (by linarith)] at hl
    rw [max_eq_right (by linarith)] at hr
    refine ⟨hA,?_,fun _ => ⟨by linarith,by linarith⟩⟩
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  rw [min_eq_right (by linarith)] at hl
  rw [max_eq_left (by linarith)] at hr
  refine ⟨hA,?_,fun h' => (hs.not_ge h').elim⟩
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith

theorem Calibrated.eventually (h : Calibrated n m s A) :
    ∀ᶠ u in 𝓝 s, Calibrated n m u (intercept n m u) ∧
      |intercept n m u - A| ≤ 2*|u-s| := by
  obtain ⟨d,hd,hm⟩ := compact_strip.exists_isMinOn
    (show strip.Nonempty from ⟨1,le_rfl,by norm_num⟩) (show ContinuousOn
      (fun y => A - s*y) strip by fun_prop)
  have he : ∀ᶠ u in 𝓝 s, 2*|u-s| < A-s*d :=
    (show Continuous (fun u => 2*|u-s|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using h.pos d hd))
  filter_upwards [he] with u hu
  have hx := h.shift (u:=u) fun y hy => hu.trans_le (hm hy)
  exact ⟨hx.1,hx.2.1⟩

theorem intercept_continuousOn (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => intercept n p.1 p.2)
      {p | Calibrated n p.1 p.2 (intercept n p.1 p.2)} := by
  intro p hp
  have h : Calibrated n p.1 p.2 (intercept n p.1 p.2) := hp
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hm : mass n p.2 r < p.1 := (mass_strict n (s:=p.2) (A:=r)
      (fun d _ => sub_lt_sub_right hr _) h.pos).trans_eq h.equal
    have hc : Continuous (fun u : ℝ × ℝ => mass n u.2 r) :=
      (mass_cont n).comp (continuous_snd.prodMk continuous_const)
    have hh : ∀ᶠ u in 𝓝 p, mass n u.2 r < u.1 := (isOpen_lt hc continuous_fst).mem_nhds hm
    filter_upwards [eventually_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with u hu hlt
    have h₁ : Calibrated n u.1 u.2 (intercept n u.1 u.2) := hu
    exact lt_of_not_ge fun hh => hlt.not_ge (h₁.equal.ge.trans
      (mass_mono n (fun _ _ => sub_le_sub_right hh _)))
  intro r hr
  have hm : p.1 < mass n p.2 r := h.equal.symm.trans_lt
    (mass_strict n (u:=p.2) (B:=r) (fun _ _ => sub_lt_sub_right hr _)
      (fun d hd => (h.pos d hd).trans (sub_lt_sub_right hr _)))
  have hc : Continuous (fun u : ℝ × ℝ => mass n u.2 r) :=
    (mass_cont n).comp (continuous_snd.prodMk continuous_const)
  have hh : ∀ᶠ u in 𝓝 p, u.1 < mass n u.2 r := (isOpen_lt continuous_fst hc).mem_nhds hm
  filter_upwards [eventually_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with u hu hlt
  have h₁ : Calibrated n u.1 u.2 (intercept n u.1 u.2) := hu
  exact lt_of_not_ge fun hh => hlt.not_ge ((mass_mono n (fun _ _ =>
    sub_le_sub_right hh _)).trans h₁.equal.le)

end CLRT.SlopeReserve

