module

public import CLRT.AnnulusExpandBoundary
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

private theorem capped_eq {t A r : ℝ} (ht : 0 < t) (hr : |r| < A) :
    exp (A*t) * capped A (1/t) r = cosh (t*r) := by
  have hp : 0 < A-r := sub_pos.mpr (abs_lt.mp hr).2
  have hm : 0 < A+r := by linarith only [(abs_lt.mp hr).1]
  have h (d : ℝ) (hd : 0 < d) : expNegInvGlue (1/t/d) = exp (-(t*d)) := by
    have h₁ : 0 < 1/t/d := by positivity
    rw [expNegInvGlue,ite_eq_right h₁.not_ge]
    congr 2
    field_simp
  rw [capped,h _ hp,h _ hm,cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,
    show A*t + -(t*(A-r)) = t*r by ring,show A*t + -(t*(A+r)) = -(t*r) by ring]

theorem embed_region (z : Noise n) {p : Point} (hp : p ∈ wide) :
    embed z p ∈ region n := by
  have hh : |z 1| ≤ ‖z‖ := norm_le_pi_norm z 1
  refine ⟨hp,mem_univ _,mem_univ _,abs_lt.mp ?_⟩
  change |z 1/(1+‖z‖)| < 2
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+‖z‖),div_lt_iff₀ (by positivity)]
  linarith only [hh,norm_nonneg z]

theorem kernel_damped (z : Noise n) {p : Point} (hp : p ∈ wide)
    (hf : Supported f) (a : ℝ) :
    kernel a f p z = exp (cost a*(1+‖z‖))*damped a f (embed z p) := by
  by_cases hy : f (radius p (u p • z)) = 0
  · simp [kernel,base,hy,damped,embed]
  have hr : 1/2 ≤ radius p (u p • z) := (hf.2 hy).1
  have ht : 0 < 1+‖z‖ := by positivity
  have hh : |phase a p (u p • z) (z 1/(1+‖z‖))| < cost a := phase_bound (embed_region z hp) hr a
  change base a f p (u p • z) * _ = exp (cost a*(1+‖z‖)) *
    (base a f p (u p • z) * capped (cost a) (1/(1+‖z‖)) (phase a p (u p • z) (z 1/(1+‖z‖))))
  rw [mul_left_comm,capped_eq ht hh]
  congr 2
  unfold phase
  have hr' : 0 < radius p (u p • z) := (by norm_num : (0:ℝ) < 1/2).trans_le hr
  field_simp


private theorem damped_support (a : ℝ) (hf : Supported f) {q : Aug n}
    (hq : q ∈ tsupport (damped a f)) : radius q.1 q.2.1 ≤ 3 := by
  have hc : Continuous (fun q : Aug n => radius q.1 q.2.1) :=
    (rad_cont n).comp (f := fun q : Aug n => (q.1,q.2.1)) (by fun_prop)
  have hs : Function.support (damped (n := n) a f) ⊆ {q | radius q.1 q.2.1 ≤ 3} := by
    intro p hp
    refine (hf.2 (show f (radius p.1 p.2.1) ≠ 0 from ?_)).2
    intro h
    exact hp (by simp [damped,base,h])
  exact closure_minimal hs (isClosed_le hc continuous_const) hq

private def box (n : ℕ) (c : ℝ) :=
  compact c ×ˢ closedBall (0:Noise n) 7 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

private theorem box_sub (n : ℕ) (hc : 0 < c) : box n c ⊆ region n := by
  intro q hq
  exact ⟨compact_wide hc hq.1,mem_univ _,mem_univ _,
    (by norm_num : (-2:ℝ) < -1).trans_le hq.2.2.2.1,hq.2.2.2.2.trans_lt (by norm_num)⟩

private theorem embed_box (z : Noise n) {p : Point} (hp : p ∈ strip c)
    (hf : Supported f) (a : ℝ) (hq : embed z p ∈ tsupport (damped a f)) :
    embed z p ∈ box n c := by
  have hh : |z 1| ≤ ‖z‖ := norm_le_pi_norm z 1
  have hpos : 0 < 1+‖z‖ := by positivity
  refine ⟨strip_compact c hp,?_,?_,?_⟩
  · have hb : ‖shifted p (u p • z)‖ ≤ 3 :=
      (sup_norm_le_sqrt (shifted p (u p • z))).trans (damped_support (q := embed z p) a hf hq)
    have hl : ‖(Pi.single 0 (x p) : Noise n)‖ ≤ 4 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr
      intro i
      rw [Pi.single_apply]
      split_ifs
      · rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(by norm_num : (-4:ℝ) ≤ 1/3).trans hp.1.1.le,
          hp.1.2.le.trans (by norm_num)⟩
      simp
    rw [mem_closedBall,dist_zero_right]
    change ‖u p • z‖ ≤ 7
    have he : u p • z = shifted p (u p • z) - Pi.single 0 (x p) := by unfold shifted; abel
    exact (congrArg norm he).trans_le ((norm_sub_le _ _).trans (by linarith))
  · change 1/(1+‖z‖) ∈ Icc (0:ℝ) 1
    exact ⟨by positivity,(div_le_one hpos).mpr (by linarith [norm_nonneg z])⟩
  change z 1/(1+‖z‖) ∈ Icc (-1:ℝ) 1
  apply abs_le.mp
  rw [abs_div,abs_of_pos hpos,div_le_one hpos]
  linarith only [hh]

theorem kernel_regular (n : ℕ) (hc : 0 < c) (a : ℝ) (hf : Supported f) :
    GaussianSmooth (strip c) (kernel (n := n) a f) := by
  have hs := (strip_compact c).trans (compact_wide hc)
  apply gaussian_of_damped (strip_open c) ((kernel_smooth a hf).mono
    (Set.prod_mono hs (Subset.rfl))) embed (damped a f) (cost a) (region_open n)
    (K := box n c) _ (box_sub n hc) (damped_smooth a hf)
    (fun z _ hp => embed_region z (hs hp)) embed_bound
    (fun z _ hp => embed_box z hp hf a) (fun z _ hp => kernel_damped z (hs hp) hf a)
  exact (compact_isCompact c).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod isCompact_Icc))

theorem mix_smooth (n : ℕ) (hc : 0 < c) (a : ℝ) (hf : Supported f) :
    ContDiffOn ℝ ∞ (mix n a f) (strip c) := (kernel_regular n hc a hf).smooth

end Expansion

end CLRT.Annulus

