module

public import CLRT.AnnulusExpandLead
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Prod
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (E × ℝ)}
  {F : E × ℝ → ℝ}

def part (F : E × ℝ → ℝ) (j : ℕ) (p : E × ℝ) :=
  iteratedDeriv j (fun t => F (p.1,t)) p.2

theorem part_smooth (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S) (j : ℕ) :
    ContDiffOn ℝ ∞ (part F j) S := by
  induction j with
  | zero =>
    rw [show part F 0 = F by ext p; simp [part]]
    exact hF
  | succ j ih =>
    have he (p : E × ℝ) (hp : p ∈ S) : part F (j+1) p =
        fderiv ℝ (part F j) p (0,1) := by
      have hd := (ih.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
      have ht : HasDerivAt (fun t : ℝ => (p.1,t)) ((0:E),(1:ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      rw [part,iteratedDeriv_succ]
      exact (hd.hasFDerivAt.comp_hasDerivAt p.2 ht).deriv
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    have hd := (ih.contDiffAt (hS.mem_nhds hp)).fderiv_right (m := ∞) (by simp)
    exact (hd.clm_apply contDiffAt_const).congr_of_eventuallyEq
      (by filter_upwards [hS.mem_nhds hp] with x hx using he x hx)

theorem taylor_bound (J : ℕ) {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ Icc 0 t, |iteratedDeriv (J+1) f x| ≤ C) :
    |f t - ∑ i ∈ Finset.range (J+1), t^i * (iteratedDeriv i f 0 / (i.factorial:ℝ))| ≤
      C/(J+1).factorial * t^(J+1) := by
  rcases ht.eq_or_lt with hz|ht
  · subst t
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have hf : ContDiffOn ℝ (J+1) f (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact fun x hx => ((h x hx).of_le (by simp)).contDiffWithinAt
  obtain ⟨x,hx,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := J) ht.ne hf
  rw [uIoo_of_lt ht] at hx
  have hco : taylorWithinEval f J (uIcc 0 t) 0 t =
      ∑ i ∈ Finset.range (J+1), t^i * (iteratedDeriv i f 0 / (i.factorial:ℝ)) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne)
      ((h _ (left_mem_Icc.mpr ht.le)).of_le (by simp)) left_mem_uIcc,smul_eq_mul]
    ring
  rw [← hco,he,abs_div,abs_mul,abs_pow,sub_zero,abs_of_pos ht,Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hb x (Ioo_subset_Icc_self hx)) (by positivity)) (by positivity)).trans_eq (by ring)


def evenCoeff (f : ℝ → ℝ) (j : ℕ) := iteratedDeriv (2*j) f 0 / ((2*j).factorial:ℝ)

theorem even_taylor (J : ℕ) {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc 0 t, ContDiffAt ℝ ∞ f x)
    (hb : ∀ x ∈ Icc 0 t, |iteratedDeriv (2*J+2) f x| ≤ C)
    (he : ∀ x : ℝ, f (-x) = f x) :
    |f t - ∑ i ∈ Finset.range (J+1), (t^2)^i * evenCoeff f i| ≤
      C/(2*J+2).factorial * (t^2)^(J+1) := by
  have hz (j : ℕ) : iteratedDeriv (2*j+1) f 0 = 0 := by
    have hh := iteratedDeriv_comp_neg (2*j+1) f 0
    rw [show (fun x => f (-x)) = f from funext he,neg_zero,smul_eq_mul,pow_succ,
      pow_mul,neg_sq,one_pow] at hh
    norm_num at hh
    linarith
  have hs (j : ℕ) : ∑ i ∈ Finset.range (2*j), t^i * (iteratedDeriv i f 0 / (i.factorial:ℝ)) =
      ∑ i ∈ Finset.range j, (t^2)^i * evenCoeff f i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ,hz]
      simp [evenCoeff,pow_mul]
  rw [← hs,← pow_mul,Nat.mul_succ]
  exact taylor_bound (2*J+1) ht h hb

theorem even_uniform {U : Set E} {r : ℝ} (hU : IsCompact U) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hs : U ×ˢ Icc 0 r ⊆ S)
    (he : ∀ x ∈ U, ∀ t, F (x,-t) = F (x,t)) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ t ∈ Icc 0 r,
      |F (x,t) - ∑ i ∈ Finset.range (J+1), (t^2)^i * evenCoeff (fun s => F (x,s)) i| ≤
        C * (t^2)^(J+1) := by
  obtain ⟨B,hB⟩ := (hU.prod isCompact_Icc).exists_bound_of_continuousOn
    ((part_smooth hS hF (2*J+2)).continuousOn.mono hs)
  refine ⟨(|B|+1)/(2*J+2).factorial,by positivity,?_⟩
  intro y hy t ht
  apply even_taylor J ht.1 _ _ (he y hy)
  · intro x hx
    exact (hF.contDiffAt (hS.mem_nhds (hs ⟨hy,⟨hx.1,hx.2.trans ht.2⟩⟩))).comp x
      (show ContDiffAt ℝ ∞ (fun t => (y,t)) x by fun_prop)
  · intro x hx
    exact (hB (y,x) ⟨hy,⟨hx.1,hx.2.trans ht.2⟩⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))


/-- Coefficients in the final variable of an even smooth family. -/
def evenPart (F : E × ℝ → ℝ) (j : ℕ) (p : E) := evenCoeff (fun t => F (p,t)) j

theorem evenPart_smooth {U : Set E} (hS : IsOpen S) (hF : ContDiffOn ℝ ∞ F S)
    (hs : ∀ p ∈ U, (p,(0:ℝ)) ∈ S) (j : ℕ) :
    ContDiffOn ℝ ∞ (evenPart F j) U := by
  exact ((part_smooth hS hF (2*j)).comp (f := fun p => (p,(0:ℝ)))
    (by fun_prop) hs).div_const ((2*j).factorial:ℝ)

theorem even_constant (f : ℝ → ℝ) : evenCoeff f 0 = f 0 := by simp [evenCoeff]

theorem even_diff_uniform {U : Set E} {r : ℝ} (hU : IsCompact U) (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hs : U ×ˢ Icc 0 r ⊆ S)
    (he : ∀ x ∈ U, ∀ t, F (x,-t) = F (x,t)) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ t ∈ Icc 0 r,
      |F (x,t) - F (x,0) - ∑ i ∈ Finset.range J, (t^2)^(i+1) * evenPart F (i+1) x| ≤
        C * (t^2)^(J+1) := by
  obtain ⟨C,hC,h⟩ := even_uniform hU hS hF hs he J
  refine ⟨C,hC,?_⟩
  intro x hx t ht
  have hh := h x hx t ht
  rw [Finset.sum_range_succ',even_constant,pow_zero,one_mul,add_comm,← sub_sub] at hh
  exact hh

end Expansion

end CLRT.Annulus

