module

public import CLRT.AnnulusProfileControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recursive regularity for the critical inverse operator in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

theorem RegularProfile.relative (hν : 0 < ν) (h : RegularProfile ν U) :
    Relative (profile ν bump) U := by
  have hh := h.control 0
  rw [iteratedDeriv_zero,Nat.add_zero] at hh
  exact profile_relative hν h.left hh.1 hh.2

private theorem euler_deriv (hc : ContDiff ℝ ∞ U) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t => t * deriv U t) x =
      x * iteratedDeriv (j+1) U x + j * iteratedDeriv j U x := by
  cases j with
  | zero => simp [iteratedDeriv_succ]
  | succ j =>
    rw [iterated_mulX (contDiff_infty_iff_deriv.mp hc).2 j]
    simp only [Nat.cast_succ, iteratedDeriv_succ']


theorem profile_step (hν : 0 < ν) (hc : ContDiff ℝ ∞ U) (hl : ∀ t ≤ (1:ℝ), U t = 0)
    (j : ℕ) (hx : 0 < x) :
    x * iteratedDeriv (j+1) (profile ν U) x =
      iteratedDeriv j U x + (-(ν:ℝ)-j) * iteratedDeriv j (profile ν U) x := by
  let P := profile ν U
  have hp : ContDiff ℝ ∞ P := profile_smooth hc hl
  have he : (fun t => t * deriv P t) =ᶠ[𝓝 x] (U + fun t => -(ν:ℝ)*P t) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hh := L_profile hν hc.continuous hy
    change -(ν:ℝ)*P y - y * deriv P y = -U y at hh
    change y * deriv P y = U y + -(ν:ℝ)*P y
    linarith
  have hd := he.iteratedDeriv_eq j
  rw [euler_deriv hp,iteratedDeriv_add ((hc.of_le (by simp)).contDiffAt)
    (((contDiff_const.mul hp).of_le (by simp)).contDiffAt),iteratedDeriv_const_mul_field] at hd
  change x * iteratedDeriv (j+1) P x = iteratedDeriv j U x + (-(ν:ℝ)-j) * iteratedDeriv j P x
  linarith


/-- The inverse in `sec:rapid` maps the residual class of order ν+2 to the
full profile class of order ν, with all derivative and endpoint bounds. -/
theorem RegularProfile.profile (hν : 0 < ν) (h : RegularProfile (ν+2) U) :
    RegularProfile ν (CLRT.Annulus.profile ν U) := by
  refine ⟨profile_smooth h.smooth h.left,fun _ ht => profile_zero h.left ht,fun j => ?_⟩
  induction j with
  | zero =>
    have hh := h.control 0
    rw [iteratedDeriv_zero,Nat.add_zero] at hh ⊢
    exact ⟨hh.1.profile hν h.left,hh.2.profile h.smooth.continuous⟩
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact (((h.control j).weaken (show ν+j ≤ ν+2+j by omega)).add
      (ih.const_mul (-(ν:ℝ)-j))).divX fun _ hx =>
        profile_step hν h.smooth h.left j (zero_lt_one.trans hx)


theorem RegularProfile.weaken {m : ℕ} (h : RegularProfile ν U) (hm : m ≤ ν) :
    RegularProfile m U :=
  ⟨h.smooth,h.left,fun j => (h.control j).weaken (Nat.add_le_add_right hm j)⟩

theorem RegularProfile.derivative (h : RegularProfile ν U) :
    RegularProfile (ν+1) (deriv U) := by
  have hc := (contDiff_infty_iff_deriv.mp h.smooth).2
  refine ⟨hc,fun t ht => ?_,fun j => ?_⟩
  · have hh : ∀ y < t, deriv U y = 0 := by
      intro y hy
      have he : U =ᶠ[𝓝 y] fun _ => 0 :=
        (gt_mem_nhds hy).mono fun z hz => h.left z (hz.le.trans ht)
      rw [he.deriv_eq,deriv_const]
    exact tendsto_nhds_unique (hc.continuous.continuousWithinAt (x := t) (s := Iio t))
      (tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin
        fun _ hy => (hh _ hy).symm))
  rw [show ν+1+j = ν+(j+1) by omega,← iteratedDeriv_succ']
  exact h.control _

theorem RegularProfile.iterated (h : RegularProfile ν U) (j : ℕ) :
    RegularProfile (ν+j) (iteratedDeriv j U) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ,← Nat.add_assoc]
    exact ih.derivative


theorem RegularProfile.mulX (h : RegularProfile (ν+1) U) :
    RegularProfile ν (fun t => t * U t) := by
  refine ⟨contDiff_id.mul h.smooth,fun t ht => by rw [h.left _ ht,mul_zero],fun j => ?_⟩
  cases j with
  | zero =>
    rw [iteratedDeriv_zero,Nat.add_zero]
    exact Controlled.mulX (by simpa using h.control 0)
  | succ j =>
    rw [iterated_mulX h.smooth]
    exact (Controlled.mulX (by rw [show ν+(j+1)+1 = ν+1+(j+1) by omega]; exact h.control _)).add
      (by rw [show ν+(j+1) = ν+1+j by omega]; exact (h.control j).const_mul _)


theorem RegularProfile.divX (h : RegularProfile ν U) :
    RegularProfile (ν+1) (fun t => U t / t) := by
  let V := fun t => U t / t
  have hl : ∀ x ≤ (1:ℝ), V x = 0 := fun x hx => by simp [V,h.left _ hx]
  have hc : ContDiff ℝ ∞ V := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases lt_or_ge x 1 with hx|hx
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hx] with y hy using hl y hy.le
    exact h.smooth.contDiffAt.div contDiffAt_id (by change x ≠ 0; positivity)
  have he : (fun t => t * V t) = U := by
    funext t
    by_cases ht : t = 0
    · simp [ht,h.left _ zero_le_one]
    exact mul_div_cancel₀ _ ht
  refine ⟨hc,hl,fun j => ?_⟩
  induction j with
  | zero =>
    rw [iteratedDeriv_zero,Nat.add_zero]
    exact (show Controlled ν U by simpa using h.control 0).divX fun t _ => congrFun he t
  | succ j ih =>
    rw [show ν+1+(j+1) = ν+(j+1)+1 by omega]
    rw [show ν+1+j = ν+(j+1) by omega] at ih
    apply ((h.control (j+1)).add (ih.const_mul (-(j+1:ℝ)))).divX
    intro t _
    have ha := congrFun (iterated_mulX hc j) t
    rw [he] at ha
    rw [ha]
    change t * iteratedDeriv (j+1) V t = _ + _ * iteratedDeriv j V t
    ring

end CLRT.Annulus

