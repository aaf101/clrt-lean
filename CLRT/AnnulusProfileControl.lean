module

public import CLRT.AnnulusProfileFar
public import CLRT.AnnulusHullBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differential closure of the critical profile class in `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Annulus
open Real

variable {C x y a b B : ℝ} {ν J : ℕ} {U : ℝ → ℝ}

variable {V : ℝ → ℝ} {m : ℕ}

def Controlled (ν : ℕ) (f : ℝ → ℝ) : Prop := Near f ∧ Far ν f

structure RegularProfile (ν : ℕ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  left : ∀ t ≤ (1:ℝ), f t = 0
  control : ∀ j, Controlled (ν+j) (iteratedDeriv j f)

theorem RegularBump.profile_class (h : RegularBump U) (ν : ℕ) :
    RegularProfile ν U :=
  ⟨h.smooth,fun _ hx => h.outside (fun hh => hx.not_gt hh.1),
    fun j => ⟨(h.iterated j).near,(h.iterated j).far _⟩⟩


theorem Controlled.transfer (h : Controlled ν U) (hC : 0 < C)
    (he : ∀ x > 1, |V x| * x^m ≤ C * (|U x| * x^ν)) : Controlled m V := by
  obtain ⟨⟨A,hA,j,hn⟩,⟨K,hK,hf⟩⟩ := h
  constructor
  · refine ⟨C*2^ν*A,by positivity,j,fun x hx => ?_⟩
    have hp : 0 < x-1 := sub_pos.mpr hx.1
    have hx₀ : 0 < x := by linarith
    have hh : |V x| ≤ C*2^ν*|U x| := by
      apply (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (n := m) hx.1.le)).trans
      apply (he x hx.1).trans
      rw [mul_assoc,mul_comm (2^ν)]
      gcongr
      linarith [hx.2]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le _)).trans
      ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left (hn x hx)
        (by positivity : 0 ≤ C*2^ν)).trans_eq (mul_assoc _ _ _).symm))
  · exact ⟨C*K,by positivity,fun x hx =>
      (he x (by linarith)).trans (mul_le_mul_of_nonneg_left (hf x hx) hC.le)⟩


theorem Controlled.weaken (h : Controlled ν U) (hm : m ≤ ν) : Controlled m U :=
  h.transfer one_pos fun x hx => by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hm) (abs_nonneg _)

theorem Controlled.const_mul (h : Controlled ν U) (c : ℝ) : Controlled ν (fun t => c * U t) := by
  apply h.transfer (show 0 < |c|+1 by positivity)
  intro t ht
  have ht₀ := zero_lt_one.trans ht
  rw [abs_mul,mul_assoc]
  gcongr
  simp

theorem Controlled.mulX (h : Controlled (ν+1) U) : Controlled ν (fun t => t * U t) := by
  apply h.transfer one_pos
  intro t ht
  rw [abs_mul,abs_of_pos (zero_lt_one.trans ht),one_mul,pow_succ]
  exact le_of_eq (by ring)

theorem Controlled.divX (h : Controlled ν U) (he : ∀ t > 1, t * V t = U t) :
    Controlled (ν+1) V := by
  apply h.transfer one_pos
  intro t ht
  rw [← he t ht,abs_mul,abs_of_pos (zero_lt_one.trans ht),one_mul,pow_succ]
  exact le_of_eq (by ring)


theorem Controlled.add (h : Controlled ν U) (g : Controlled ν V) :
    Controlled ν (fun x => U x + V x) := by
  obtain ⟨⟨A,hA,j,hn⟩,⟨K,hK,hf⟩⟩ := h
  obtain ⟨⟨B,hB,l,gn⟩,⟨G,hG,gf⟩⟩ := g
  constructor
  · refine ⟨A+B,by positivity,j+l,fun x hx => ?_⟩
    have hp : 0 ≤ x-1 := sub_nonneg.mpr hx.1.le
    have hu : x-1 ≤ 1 := by linarith [hx.2]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp _)).trans
    rw [add_mul,add_mul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu
        (Nat.le_add_right j l)) (abs_nonneg _)).trans (hn x hx)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu
      (Nat.le_add_left l j)) (abs_nonneg _)).trans (gn x hx)
  · refine ⟨K+G,by positivity,fun x hx => ?_⟩
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity : 0 ≤ x^ν)).trans
    rw [add_mul]
    exact add_le_add (hf x hx) (gf x hx)


theorem iterated_mulX (hc : ContDiff ℝ ∞ U) (j : ℕ) :
    iteratedDeriv (j+1) (fun t => t * U t) =
      fun t => t * iteratedDeriv (j+1) U t + (j+1:ℝ)*iteratedDeriv j U t := by
  induction j with
  | zero =>
    funext x
    have hd := (hasDerivAt_id' x).mul (hc.differentiable (by simp) x).hasDerivAt
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,Nat.cast_zero,zero_add,one_mul]
    exact hd.deriv.trans (by ring)
  | succ j ih =>
    funext x
    have ha := (hc.differentiable_iteratedDeriv j (by simp) x).hasDerivAt
    have hb := (hc.differentiable_iteratedDeriv (j+1) (by simp [-Nat.cast_add]) x).hasDerivAt
    have hd := ((hasDerivAt_id' x).mul hb).add (ha.const_mul (j+1:ℝ))
    rw [iteratedDeriv_succ,ih]
    apply hd.deriv.trans
    simp only [iteratedDeriv_succ, Nat.cast_succ]
    ring


theorem RegularProfile.add (h : RegularProfile ν U) (g : RegularProfile ν V) :
    RegularProfile ν (fun t => U t + V t) := by
  refine ⟨h.smooth.add g.smooth,fun t ht => by rw [h.left _ ht,g.left _ ht,add_zero],fun j => ?_⟩
  have he : iteratedDeriv j (fun t => U t + V t) =
      fun t => iteratedDeriv j U t + iteratedDeriv j V t := by
    funext x
    exact iteratedDeriv_add ((h.smooth.of_le (by simp)).contDiffAt)
      ((g.smooth.of_le (by simp)).contDiffAt)
  rw [he]
  exact (h.control j).add (g.control j)

theorem RegularProfile.const_mul (h : RegularProfile ν U) (c : ℝ) :
    RegularProfile ν (fun t => c * U t) := by
  refine ⟨contDiff_const.mul h.smooth,fun t ht => by rw [h.left _ ht,mul_zero],fun j => ?_⟩
  rw [show iteratedDeriv j (fun t => c * U t) = fun t => c * iteratedDeriv j U t from
    funext fun _ => iteratedDeriv_const_mul_field c U]
  exact (h.control j).const_mul c

theorem regular_profile_sum {ι : Type*} (ν : ℕ) (S : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, RegularProfile ν (f i)) :
    RegularProfile ν (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using regular_zero.profile_class ν
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end CLRT.Annulus

