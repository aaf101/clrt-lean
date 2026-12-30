module

public import CLRT.AnnulusExpandLinear
public import CLRT.AnnulusHullJet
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


variable {z r t d α : ℝ} {b : ℕ → ℝ} {J : ℕ}

variable {m l j : ℕ} {K : ℝ}

open scoped Classical
open Finset (range)

/-- Each Taylor coefficient depends on a finite jet of the weight at
the annular point. Coefficient functions on the interior are smooth. -/
theorem operator_diff (n : ℕ) (z : ℝ) (a : ℝ) (hb : b 0 = c) (hc : 0 < c)
    (J j l : ℕ) : Differential (operator n z b J a j l) := by
  constructor
  · intro f hf x hx
    by_cases h : l = 0
    · by_contra ht
      exact hx (by simp [operator,h,Function.notMem_support.mp
        (show x ∉ Function.support f from fun he => ht (hf.support he))])
    by_contra ht
    by_cases h' : x ∈ annulus
    · exact hx (by simp [operator,h,h',mixed_support n a J j l hc hb hf h' ht])
    exact hx (by simp [operator,h,h'])
  by_cases hl : l = 0
  · refine ⟨1,fun _ _ => coeff z j a,fun _ => contDiffOn_const,?_⟩
    intro f _ x _
    simp [operator,hl]
  obtain ⟨N,φ,p,hφ,hp,he⟩ := jet_basis (2*l)
  let M (k : ℕ) := mixed (model n a b J (φ k)) l j
  have hM (k : ℕ) : ContDiffOn ℝ ∞ (M k) (Ioo (1/2:ℝ) 3) :=
    mixed_smooth (window_open b J c) (model_smooth n a b J hc (hφ k))
      (window_center hc hb J) _ _
  refine ⟨2*l+1,fun i x => ∑ k ∈ range N, p i k x * M k x,?_,?_⟩
  · intro i
    exact ContDiffOn.sum (fun k _ => (hp i k).contDiffOn.mul (hM k))
  intro f hf x hx
  obtain ⟨K,hK,hr⟩ := he f hf x hx
  let w (k : ℕ) := ∑ i ∈ range (2*l+1), p i k x * iteratedDeriv i f x
  have hx' : x ∈ annulus :=
    ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans hx.1,hx.2.trans (by norm_num)⟩
  have hzero := mixed_zero n a J j l hc hb
    (residue_supported (regular_supported hf) hφ w N) hx' hK hr
  rw [residue_mixed n a hb hc J l j (regular_supported hf) hφ w N hx',
    sub_eq_zero] at hzero
  rw [operator,ite_eq_right hl,ite_eq_left hx',hzero]
  simp only [w,M,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Appendix F.2. The actual boundary contrast admits the simultaneous
angular and inverse-scale expansion on the full annulus. -/
theorem expansion (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (J : ℕ) :
    ∃ G, ExpansionFamily J (zStar hα) (A n α) G := by
  obtain ⟨b,hb,_,h⟩ := cutoff_series n hα
  refine ⟨operator n (zStar hα) b J,?_,?_,?_⟩
  · exact fun a j l =>
      operator_diff n (zStar hα) a hb (sq_pos_of_pos (zStar_spec hα).1) J j l
  · exact fun a j f x => operator_zero _ _ _ _ _ _ _ _
  · exact fun a _ _ hf => estimate n a ⟨hb,h J⟩ hf

end Expansion

end CLRT.Annulus

