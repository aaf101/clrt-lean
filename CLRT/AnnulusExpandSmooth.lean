module

public import CLRT.AnnulusExpandDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real

open scoped ContDiff
namespace CLRT.Annulus
open Conditional (gaussian)


namespace Expansion
variable {n : ℕ} {a c : ℝ} {f : ℝ → ℝ}

theorem boundary_pos {p : Point} (hp : p ∈ wide) : 0 < boundary p := by
  have hx : 0 < x p := (by norm_num : (0:ℝ) < 1/4).trans hp.1.1
  have ht : 0 < trial p := hp.2.2.2
  have h₁ : x p^2/(x p^2+u p^2*trial p) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have h₂ : h p ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact abs_lt.mpr hp.2.2.1
  exact mul_pos ht (sub_pos.mpr ((mul_le_of_le_one_left (sq_nonneg _) h₁).trans_lt h₂))

theorem root_smooth {p : Point} (hp : p ∈ wide) :
    ContDiffAt ℝ ∞ (fun q => √(boundary q)) p := by
  have hx : 0 < x p := (by norm_num : (0:ℝ) < 1/4).trans hp.1.1
  have ht : 0 < trial p := hp.2.2.2
  have hd : x p^2+u p^2*trial p ≠ 0 := by positivity
  apply ContDiffAt.sqrt _ (boundary_pos hp).ne'
  unfold boundary x trial u h at *
  fun_prop (disch := assumption)

theorem rad_cont (n : ℕ) : Continuous (fun q : Point × Noise n => radius q.1 q.2) := by
  unfold radius colSq shifted x
  simp only [Pi.add_apply,Pi.single_apply]
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  split_ifs <;> fun_prop

theorem rad_smooth {q : Point × Noise n} (hq : 0 < radius q.1 q.2) :
    ContDiffAt ℝ ∞ (fun q : Point × Noise n => radius q.1 q.2) q := by
  apply ContDiffAt.sqrt (f := fun p : Point × Noise n => colSq (shifted p.1 p.2)) _ (Real.sqrt_pos.mp hq).ne'
  unfold colSq shifted x
  simp only [Pi.add_apply,Pi.single_apply]
  apply ContDiffAt.sum
  intro i _
  split_ifs <;> fun_prop

theorem base_smooth {q : Point × Noise n} (hp : q.1 ∈ wide)
    (hr : 0 < radius q.1 q.2) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun q : Point × Noise n => base a f q.1 q.2) q := by
  have hr' := rad_smooth hr
  have hd : ContDiffAt ℝ ∞ (fun p : Point × Noise n => √(boundary p.1)) q :=
    (root_smooth hp).comp q contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun p : Point × Noise n => f (radius p.1 p.2)) q :=
    hf.contDiffAt.comp q hr'
  unfold base x
  fun_prop (disch := exact hr.ne')


def Supported (f : ℝ → ℝ) := ContDiff ℝ ∞ f ∧ Function.support f ⊆ Icc (1/2:ℝ) 3

theorem Supported.zero (hf : Supported f) {p : Point} {y : Noise n}
    (h : radius p y < 1/2) (a : ℝ) : base a f p y = 0 := by
  have he : f (radius p y) = 0 := by
    by_contra hh
    exact (h.not_ge (hf.2 hh).1)
  simp [base,he]

def displace (q : Point × Noise n) : Point × Noise n := (q.1,u q.1 • q.2)

theorem kernel_smooth (a : ℝ) (hf : Supported f) :
    ContDiffOn ℝ ∞ (kernel (n := n) a f).uncurry (wide ×ˢ univ) := by
  intro p hp
  have hd : ContDiff ℝ ∞ (@displace n) := by unfold displace u; fun_prop
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_ge (radius p.1 (u p.1 • p.2)) (1/2) with hr|hr
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((rad_cont n).comp hd.continuous).continuousAt.eventually
      (gt_mem_nhds hr)] with y hy
    exact (congrArg (· * _) (hf.zero (p := y.1) (y := u y.1 • y.2) hy a)).trans (zero_mul _)
  have hr' : 0 < radius p.1 (u p.1 • p.2) := (by norm_num : (0:ℝ)<1/2).trans_le hr
  have hb : ContDiffAt ℝ ∞ (fun y : Point × Noise n => base a f y.1 (u y.1 • y.2)) p :=
    (base_smooth (q := displace p) hp.1 hr' hf.1 a).comp p hd.contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun y : Point × Noise n => radius y.1 (u y.1 • y.2)) p :=
    (rad_smooth (q := displace p) hr').comp p hd.contDiffAt
  unfold Function.uncurry kernel h x
  fun_prop (disch := exact hr'.ne')


def region (n : ℕ) : Set (Aug n) :=
  wide ×ˢ univ ×ˢ univ ×ˢ Ioo (-2:ℝ) 2

theorem region_open (n : ℕ) : IsOpen (region n) :=
  wide_open.prod (isOpen_univ.prod (isOpen_univ.prod isOpen_Ioo))

theorem phase_bound {q : Aug n} (hq : q ∈ region n) (hr : 1/2 ≤ radius q.1 q.2.1) (a : ℝ) :
    |phase a q.1 q.2.1 q.2.2.2| < cost a := by
  have hx : |x q.1| ≤ 4 := (abs_lt.mpr ⟨(by norm_num : (-4:ℝ) < 1/4).trans hq.1.1.1,
    hq.1.1.2⟩).le
  have hh : |h q.1| ≤ 1 := (abs_lt.mpr hq.1.2.2.1).le
  have hz : |q.2.2.2| ≤ 2 := (abs_lt.mpr hq.2.2.2).le
  simp only [phase,abs_div,abs_mul,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hr)]
  calc
    _ ≤ |a| * 1*4*2/(1/2) := by gcongr
    _ < cost a := by unfold cost; linarith only [abs_nonneg a]

theorem damped_smooth (a : ℝ) (hf : Supported f) :
    ContDiffOn ℝ ∞ (damped a f) (region n) := by
  intro p hp
  let proj : Aug n → Point × Noise n := fun p => (p.1,p.2.1)
  have hd : ContDiff ℝ ∞ proj := by unfold proj; fun_prop
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_ge (radius p.1 p.2.1) (1/2) with hr|hr
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((rad_cont n).comp hd.continuous).continuousAt.eventually
      (gt_mem_nhds hr)] with y hy
    exact (congrArg (· * _) (hf.zero (p := y.1) (y := y.2.1) hy a)).trans (zero_mul _)
  have hr' : 0 < radius p.1 p.2.1 := (by norm_num : (0:ℝ)<1/2).trans_le hr
  have hb : ContDiffAt ℝ ∞ (fun y : Aug n => base a f y.1 y.2.1) p :=
    (base_smooth (q := proj p) hp.1 hr' hf.1 a).comp p hd.contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun y : Aug n => radius y.1 y.2.1) p :=
    (rad_smooth (q := proj p) hr').comp p hd.contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun y : Aug n => phase a y.1 y.2.1 y.2.2.2) p := by
    unfold phase x h
    fun_prop (disch := exact hr'.ne')
  obtain ⟨hl,hu⟩ := abs_lt.mp (phase_bound hp hr a)
  have hm := (sub_pos.mpr hu).ne'
  unfold damped capped
  refine hb.mul (ContDiffAt.div_const (ContDiffAt.add ?_ ?_) _)
  · apply expNegInvGlue.contDiff.contDiffAt.comp p
    fun_prop (disch := exact hm)
  · apply expNegInvGlue.contDiff.contDiffAt.comp p
    have ht : cost a + phase a p.1 p.2.1 p.2.2.2 ≠ 0 := by linarith only [hl]
    fun_prop (disch := exact ht)

end Expansion

end CLRT.Annulus

