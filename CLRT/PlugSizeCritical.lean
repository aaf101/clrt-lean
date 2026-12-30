module

public import CLRT.PlugSizeResidual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calibration as the nominal index varies in `sec:plugsize`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.PlugSize
open Real

open Conditional FirstOrder

variable {k n m : ℕ} {b c t x y α γ : ℝ}

abbrev Index := ↥(Ioo (0:ℝ) 1)

def star (p : Index) := zStar p.2 ^ 2

def critical (n : ℕ) (p : Index) (q : ℝ) := cutoff p.2 n q

theorem star_pos (p : Index) : 0 < star p := sq_pos_of_pos (zStar_spec p.2).1

theorem star_tail (p : Index) : Rearrange.tail (chiSqLaw 1) (star p) = p := by
  have h := zStar_cdf p.2
  rw [chiSqLaw_cdf_alias] at h
  unfold star
  linarith

theorem star_strict : StrictAnti star := by
  intro p q hpq
  by_contra! h
  have he := (chiSqLaw_tail_strict 0).antitoneOn (star_pos p).le (star_pos q).le h
  rw [star_tail,star_tail] at he
  exact (show (p:ℝ) < q from hpq).not_ge he

theorem star_cont : Continuous star := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : Tendsto (fun q : Index => (q:ℝ)) (𝓝 p) (𝓝 (p:ℝ)) :=
    continuous_subtypeVal.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h₀|h₀
    · exact Eventually.of_forall (fun q => h₀.trans (star_pos q))
    have hp := chiSqLaw_tail_strict 0 h₀ (star_pos p).le ha
    rw [star_tail] at hp
    filter_upwards [h.eventually_lt_const hp] with q hq
    by_contra! h'
    exact hq.not_ge (((chiSqLaw_tail_strict 0).antitoneOn (star_pos q).le h₀ h').trans_eq
      (star_tail q))
  · intro a ha
    have h₀ := (star_pos p).le.trans ha.le
    have hp := chiSqLaw_tail_strict 0 (star_pos p).le h₀ ha
    rw [star_tail] at hp
    filter_upwards [h.eventually_const_lt hp] with q hq
    by_contra! h'
    exact hq.not_ge ((star_tail q).symm.trans_le
      ((chiSqLaw_tail_strict 0).antitoneOn h₀ (star_pos q).le h'))

theorem star_at_zero {ι : Type*} {l : Filter ι} {p : ι → Index}
    (hp : Tendsto (fun i => (p i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => star (p i)) l atTop := by
  apply tendsto_atTop.2
  intro a
  let A := max a 0
  have hA : 0 ≤ A := le_max_right _ _
  have h₁ := chiSqLaw_tail_strict 0 hA (hA.trans (le_add_of_nonneg_right zero_le_one))
    (show A < A+1 by linarith)
  have h₂ : 0 ≤ Rearrange.tail (chiSqLaw 1) (A+1) := by
    rw [Rearrange.tail_eq]; exact measureReal_nonneg
  filter_upwards [hp.eventually_lt_const (h₂.trans_lt h₁)] with i hi
  apply le_trans (le_max_left a 0)
  by_contra! h
  exact hi.not_ge ((chiSqLaw_tail_strict 0 (star_pos (p i)).le hA h).le.trans_eq
    (star_tail _))

theorem critical_strict (n : ℕ) (q : ℝ) : StrictAnti (fun p => critical n p q) := by
  cases n with
  | zero => exact star_strict
  | succ n =>
    exact fun p r h => Calibration.cutoff_strictAnti_level (chiCalibration n)
      (le_max_right q 0) p.2 r.2 h

theorem critical_below (n : ℕ) (p : Index) (q : ℝ) :
    star p ≤ critical n p q := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (Calibration.cutoff_bounds (chiCalibration n) p.2
      (le_max_right q 0) (star_pos p) (zStar_cdf p.2)).1.le

theorem critical_pos (n : ℕ) (p : Index) (q : ℝ) :
    0 < critical n p q := (star_pos p).trans_le (critical_below n p q)

theorem critical_anti (n : ℕ) (p : Index) : Antitone (critical n p) := by
  cases n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n =>
    intro a b h
    exact (Calibration.cutoff_strictAnti (chiCalibration n) p.2).antitoneOn
      (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)

variable {ι : Type*} {l : Filter ι} {p : ι → Index} {r : Index} {q : ι → ℝ}

theorem critical_tendsto (n : ℕ) (hp : Tendsto p l (𝓝 r)) (hq : Tendsto q l (𝓝 x)) :
    Tendsto (fun i => critical n (p i) (q i)) l (𝓝 (critical n r x)) := by
  cases n with
  | zero => exact (star_cont.tendsto r).comp hp
  | succ n =>
    have he : Tendsto (fun i => ((p i:ℝ),max (q i) 0)) l
        (𝓝[Ioo (0:ℝ) 1 ×ˢ Ici 0] ((r:ℝ),max x 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_subtypeVal.tendsto r).comp hp).prodMk_nhds
        (hq.max tendsto_const_nhds), Eventually.of_forall (fun i => ⟨(p i).2, le_max_right _ _⟩)⟩
    exact (Calibration.cutoff_joint_continuous (chiCalibration n)
      ((r:ℝ),max x 0) ⟨r.2,le_max_right _ _⟩).tendsto.comp he

theorem critical_infinity (n : ℕ) (hp : Tendsto p l (𝓝 r)) (hq : Tendsto q l atTop) :
    Tendsto (fun i => critical n (p i) (q i)) l (𝓝 (star r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [((star_cont.tendsto r).comp hp).eventually_const_lt ha] with i hi
    exact hi.trans_le (critical_below _ _ _)
  · intro a ha
    obtain ⟨Q,hQ⟩ := ((cutoff_limit n r.2).eventually_lt_const ha).exists
    have he := critical_tendsto n hp (tendsto_const_nhds (x:=Q))
    filter_upwards [he.eventually_lt_const hQ,hq.eventually (eventually_ge_atTop Q)]
      with i hi h
    exact (critical_anti n (p i) h).trans_lt hi

end CLRT.PlugSize
