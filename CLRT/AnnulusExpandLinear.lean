module

public import CLRT.AnnulusExpandVanish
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

def residue {E : Type} (F : E → ℝ) (φ : ℕ → E → ℝ) (w : ℕ → ℝ) (N : ℕ) (p : E) :=
  F p - ∑ i ∈ Finset.range N, w i * φ i p

variable {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {N : ℕ}

theorem residue_supported (hf : Supported f) (hφ : ∀ i, Supported (φ i)) (w : ℕ → ℝ) (N : ℕ) :
    Supported (residue f φ w N) := by
  refine ⟨hf.1.sub (ContDiff.sum (fun i _ => contDiff_const.mul (hφ i).1)),?_⟩
  intro y hy
  by_contra hm
  have he : f y = 0 := by_contra fun hn => hm (hf.2 hn)
  have hh (i : ℕ) : φ i y = 0 := by_contra fun hn => hm ((hφ i).2 hn)
  exact hy (by simp [residue,he,hh])

theorem residue_model (n : ℕ) (a : ℝ) (b : ℕ → ℝ) (J : ℕ)
    (hf : Supported f) (hφ : ∀ i, Supported (φ i)) (w : ℕ → ℝ) (N : ℕ) :
    model n a b J (residue f φ w N) =
      residue (model n a b J f) (fun i => model n a b J (φ i)) w N := by
  funext p
  let q := trialPoint b J p
  have he (z : Noise n) : kernel a (residue f φ w N) q z =
      kernel a f q z - ∑ i ∈ Finset.range N, w i * kernel a (φ i) q z := by
    simp only [kernel,base,residue,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : ℕ) (_ : i ∈ Finset.range N) : Integrable
      (fun z => w i * kernel a (φ i) q z) (gaussian (0:Noise n)) :=
    (mix_integrable n a (hφ i) q).const_mul _
  change (∫ z : Noise n, kernel a (residue f φ w N) q z ∂gaussian 0) = _
  simp_rw [he]
  rw [integral_sub (mix_integrable n a hf q) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]
  simp only [integral_const_mul]
  rfl

theorem residue_even (hf : ContDiffAt ℝ ∞ f 0) (hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) 0)
    (w : ℕ → ℝ) (N l : ℕ) :
    evenCoeff (residue f φ w N) l =
      evenCoeff f l - ∑ i ∈ Finset.range N, w i * evenCoeff (φ i) l := by
  have hle (m : ℕ) : (m:ℕ∞ω) ≤ ∞ := by simp
  let ψ (i : ℕ) := fun x => w i * φ i x
  have hh (i : ℕ) (_ : i ∈ Finset.range N) : ContDiffAt ℝ (2*l:ℕ) (ψ i) 0 :=
    (contDiffAt_const.mul (hφ i)).of_le (hle _)
  have hh' : ContDiffAt ℝ (2*l:ℕ) (∑ i ∈ Finset.range N, ψ i) 0 := by
    simp_rw [show (∑ i ∈ Finset.range N, ψ i) = fun x => ∑ i ∈ Finset.range N, ψ i x from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiffAt.sum hh
  rw [evenCoeff,show residue f φ w N = f - ∑ i ∈ Finset.range N, ψ i by
    ext x; simp [residue,ψ,Finset.sum_apply]]
  rw [iteratedDeriv_sub (hf.of_le (hle _)) hh',iteratedDeriv_sum hh,sub_div,Finset.sum_div]
  simp only [ψ,iteratedDeriv_const_mul_field,evenCoeff,mul_div_assoc]


theorem residue_mixed (n : ℕ) (a : ℝ) (hb : b 0 = c) (hc : 0 < c) (J l j : ℕ)
    (hf : Supported f) (hφ : ∀ i, Supported (φ i)) (w : ℕ → ℝ) (N : ℕ)
    (hr : r ∈ annulus) :
    mixed (model n a b J (residue f φ w N)) l j r =
      mixed (model n a b J f) l j r - ∑ i ∈ Finset.range N,
        w i * mixed (model n a b J (φ i)) l j r := by
  have h0 : (r,(0:ℝ)) ∈ openBox := box_sub_open ⟨hr,by constructor <;> norm_num⟩
  have smooth₁ {g : ℝ → ℝ} (hg : Supported g) (t : ℝ) (ht : (r,t) ∈ openBox) :
      ContDiffAt ℝ ∞ (fun u => model n a b J g ((r,t),u)) 0 := by
    have h₁ := (model_smooth n a b J hc hg).contDiffAt
      ((window_open b J c).mem_nhds (window_center hc hb J _ ht))
    exact h₁.comp 0 (show ContDiffAt ℝ ∞ (fun u => ((r,t),u)) (0:ℝ) by fun_prop)
  have smooth₂ {g : ℝ → ℝ} (hg : Supported g) :
      ContDiffAt ℝ ∞ (fun t => evenPart (model n a b J g) l (r,t)) 0 := by
    have h₁ := evenPart_smooth (window_open b J c) (model_smooth n a b J hc hg)
      (window_center hc hb J) l
    exact (h₁.contDiffAt (box_open.mem_nhds h0)).comp 0
      (show ContDiffAt ℝ ∞ (fun t => (r,t)) (0:ℝ) by fun_prop)
  have he : (fun t => evenPart (model n a b J (residue f φ w N)) l (r,t)) =ᶠ[𝓝 0]
      residue (fun t => evenPart (model n a b J f) l (r,t))
        (fun i t => evenPart (model n a b J (φ i)) l (r,t)) w N := by
    filter_upwards [(show ContinuousAt (fun t => (r,t)) (0:ℝ) by fun_prop)
      (box_open.mem_nhds h0)] with t ht
    rw [residue_model n a b J hf hφ w N]
    exact residue_even (smooth₁ hf t ht) (fun i => smooth₁ (hφ i) t ht) w N l
  apply Eq.trans _ (residue_even (smooth₂ hf) (fun i => smooth₂ (hφ i)) w N j)
  exact congrArg (· / ((2*j).factorial:ℝ)) (he.iteratedDeriv_eq (2*j))

end Expansion

end CLRT.Annulus

