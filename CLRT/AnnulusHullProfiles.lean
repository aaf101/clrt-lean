module

public import CLRT.AnnulusHullWeights
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Assembly of the finite annulus profiles in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

/-- `sec:rapid`, F.2–F.3. Signed radial profiles for the selected shifts
and the remaining coefficient at the critical level. -/
structure Profiles (J : ℕ) (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ) :
    Prop where
  nonempty : S.Nonempty
  pos : ∀ a ∈ S, 0 < a
  head : ∀ a ∈ S, ∃ p : ℝ, 0 < p ∧ ∀ x, f a 0 x = p * bump x
  regular : ∀ a ∈ S, ∀ i ≤ J, RegularBump (f a i)
  initial : U 0 = bump
  residual : ∀ i ≤ J, RegularBump (U i)

variable {G : ℝ → ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ}
  {S : Finset ℝ} {f : ℝ → ℕ → ℝ → ℝ} {U : ℕ → ℝ → ℝ} {z : ℝ}

private theorem residual_polynomial (hJ : 2 ≤ J)
    (h₁ : z = 1 → U = collected S f G 1)
    (h₀ : ∀ j ∈ Icc (if z = 1 then 2 else 1) J, ∀ l ≤ J, ∀ x,
      collected S f G j l x = 0) (B x w : ℝ) :
    (∑ j ∈ range J, w^(j+1) * ∑ l ∈ range (J+1), (1/B^2)^l *
      collected S f G (j+1) l x) =
    if z = 1 then w * assembled J U B x else 0 := by
  by_cases hz : z = 1
  · rw [ite_eq_left hz,h₁ hz,Finset.sum_eq_single 0]
    · simp [assembled]
    · intro j hj hn
      have h : j+1 ∈ Icc (if z = 1 then 2 else 1) J := by
        rw [ite_eq_left hz]
        exact ⟨by omega,Finset.mem_range.mp hj⟩
      rw [Finset.sum_eq_zero (fun l hl => mul_eq_zero_of_right _
        (h₀ _ h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) x)),mul_zero]
    intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim
  rw [ite_eq_right hz]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h : j+1 ∈ Icc (if z = 1 then 2 else 1) J := by
    rw [ite_eq_right hz]
    exact ⟨by omega,Finset.mem_range.mp hj⟩
  rw [Finset.sum_eq_zero (fun l hl => mul_eq_zero_of_right _
    (h₀ _ h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) x)),mul_zero]


variable {n : ℕ} {α : ℝ}

private theorem remaining_profile (h : ExpansionFamily J z (Expansion.A n α) G)
    (S : Finset ℝ) (p : ℝ → ℝ) (f : ℝ → ℕ → ℝ → ℝ)
    (hf : ∀ a x, f a 0 x = p a * bump x)
    (hr : ∀ l ≤ J, ∀ a, RegularBump (f a l))
    (hn : (∑ a ∈ S, p a * (if z = 1 then coeff 1 1 a else 1)) = 1) :
    ∃ U : ℕ → ℝ → ℝ, U 0 = bump ∧ (∀ i ≤ J, RegularBump (U i)) ∧
      (z = 1 → U = collected S f G 1) := by
  by_cases hz : z = 1
  · subst z
    simp only [ite_true] at hn
    have hu := remaining_term S (fun a => coeff 1 1 a) (fun a => G a 1) p
      (fun l a => f a l) hn hf hr (fun a _ g _ => h.lead a 0 g)
      (fun a _ l _ _ _ hg => (h.diff a 1 l).regular hg)
    exact ⟨collected S f G 1,hu.1,hu.2,fun _ => rfl⟩
  exact ⟨fun _ => bump,rfl,fun _ _ => regular_bump,fun h' => (hz h').elim⟩


/-- `sec:rapid`, F.1–F.3. The finite mixture cancels through every requested
order. Only at the threshold does the linear term remain, with the normalized
leading profile and the same smoothness bounds as the corrections. -/
theorem annulus_profiles (n : ℕ) (α z : ℝ) (hz : 1 ≤ z) {J : ℕ} (hJ : 2 ≤ J)
    (h : ∃ G, ExpansionFamily J z (Expansion.A n α) G) :
    ∃ (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ) (U : ℕ → ℝ → ℝ), Profiles J S f U ∧
      Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (assembled J (f a) B) B x w)
        (fun B x w => if z = 1 then w * assembled J U B x else 0) := by
  obtain ⟨G,hG⟩ := h
  obtain ⟨S,hs,ha,_,p,hp,hn,he,R,hR⟩ := limiting_boundary hz hJ
  let j₀ : ℕ := if z = 1 then 2 else 1
  let D (a : ℝ) (j : Icc j₀ J) := coeff z j.val a
  let W (a : ℝ) (j : Icc j₀ J) := G a j.val
  have hi (a : ℝ) (_ : a ∈ S) (i : Icc j₀ J) (f : ℝ → ℝ) (_ : RegularBump f)
      (x : ℝ) : W a i 0 f x = D a i * f x := by
    have h₀ : 1 ≤ j₀ := by unfold j₀; split <;> omega
    have h₁ := h₀.trans i.property.1
    unfold W D
    rw [← Nat.sub_add_cancel h₁]
    exact hG.lead a _ f x
  obtain ⟨g,hg,hr,hc⟩ := corrections_finite J S D W p R he hR hi
    (fun a _ i l _ _ _ hu => (hG.diff a i.val l).regular hu)
  let f (a : ℝ) (l : ℕ) := g l a
  obtain ⟨U,hu,ht,hu'⟩ := remaining_profile hG S p f hg hr hn
  have hpf : Profiles J S f U :=
    ⟨hs,ha,fun a ha' => ⟨p a,hp a ha',hg a⟩,fun a _ l hl => hr l hl a,hu,ht⟩
  refine ⟨S,f,U,hpf,?_⟩
  obtain ⟨C,hC,hm⟩ := hG.weighted S ha f hpf.regular
  refine ⟨C,hC,?_⟩
  filter_upwards [hm] with B hB x hx w hw
  have he' : ∀ j ∈ Icc j₀ J, ∀ l ≤ J, ∀ y, collected S f G j l y = 0 :=
    fun j hj l hl y => hc l hl ⟨j,hj⟩ y
  rw [← residual_polynomial hJ hu' he']
  exact hB x hx w hw

end CLRT.Annulus
