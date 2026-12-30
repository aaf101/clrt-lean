module

public import CLRT.PlugDecision
public import CLRT.PlugAngleDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

open FirstOrder
variable {N : ℕ} {γ : ℝ}

structure Pair (N : ℕ) where
  low : ℝ
  high : ℝ
  r : ℝ
  low_pos : 0 < low
  gap : low < high
  high_lt : high < 1
  r_pos : 0 < r
  small : 16*r < 1/(N:ℝ)
  r_lt : r < 1

namespace Pair
variable (P : Pair N)

def lin (s : ℝ) := P.low+(P.high-P.low)*s

def minus (e : Bool) : Mat :=
  (P.lin P.r,(if e then 1 else -1)*(P.high-P.low)*√(P.r*(1-P.r)), P.lin (1-P.r))

def plus (s : ℝ) : Mat := P.lin s • Id2

theorem lin_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : P.lin s ∈ Icc P.low P.high := by
  have hg := sub_pos.mpr P.gap
  unfold lin
  exact ⟨le_add_of_nonneg_right (mul_nonneg hg.le hs.1),
    by linarith only [mul_le_mul_of_nonneg_left hs.2 hg.le]⟩

theorem roots (e : Bool) : hi (P.minus e) = P.high ∧ lo (P.minus e) = P.low := by
  have hr := P.r_pos
  have h := P.gap
  have hs := sub_pos.mpr P.r_lt
  have hd : ((P.minus e).1-(P.minus e).2.2)^2+4*(P.minus e).2.1^2 =
      (P.high-P.low)^2 := by
    cases e <;> simp only [minus,lin,Bool.false_eq_true,↓reduceIte,mul_pow,
      sq_sqrt (mul_pos hr hs).le] <;> ring
  unfold hi lo gramMinus gramPlus
  rw [hd,sqrt_sq (sub_nonneg.mpr h.le)]
  simp only [minus,lin]
  constructor <;> ring

theorem minus_domain (e : Bool) : P.minus e ∈ domain := by
  rw [domain_roots,(P.roots e).1,(P.roots e).2]
  exact ⟨P.low_pos,P.high_lt⟩

theorem plus_roots (s : ℝ) : hi (P.plus s) = P.lin s ∧ lo (P.plus s) = P.lin s := by
  simp [hi,lo,gramPlus,gramMinus,plus,Id2]

theorem plus_domain {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : P.plus s ∈ domain := by
  rw [domain_roots,(P.plus_roots s).1,(P.plus_roots s).2]
  exact ⟨P.low_pos.trans_le (P.lin_mem hs).1,(P.lin_mem hs).2.trans_lt P.high_lt⟩

theorem plus_accept (n m : ℕ) (hγ : γ ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    margin n m hγ (P.plus s) < 0 := by
  have hp : (P.plus s).1 = P.lin s := by simp [plus,Id2]
  rw [margin,score,hp,(P.plus_roots s).2,sub_self,sub_neg]
  exact cutoff_positive n hγ _

/-- `sec:plugexchange`. The nominal index determines one rejected
pair with a sufficiently small component on the first axis. -/
theorem choose_pair (n : ℕ) (hm : 0 < m) (hN : 1 ≤ N) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ P : Pair N, ∀ e, 0 < margin n m hγ (P.minus e) := by
  let c := cutoff hγ n 0 + 1
  have hc : 0 < c := add_pos (cutoff_positive n hγ 0) one_pos
  let A := 64*(N:ℝ)*c+1
  have hA : 64*(N:ℝ)*c < A := lt_add_one _
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha : 2*c < A := by linarith only [hc,hA,mul_le_mul_of_nonneg_right hn hc.le]
  let u := unspectral m (A/2)
  let l := unspectral m A
  let p := unspectral m (A/2+c)
  obtain ⟨hu,hup,hpl,hl,hs,_,_⟩ := exchange_geometry hm' hc ha
  obtain ⟨hr,_,hr'⟩ := exchange_weight hm' hc hn hA
  have hh : u < l := hup.trans hpl
  let P : Pair N := ⟨u,l,(p-u)/(l-u),hu,hh,hl,hr,hr',
    (div_lt_one (sub_pos.mpr hh)).mpr (sub_lt_sub_right hpl _)⟩
  have hp (e : Bool) : (P.minus e).1 = p := by
    change u+(l-u)*((p-u)/(l-u)) = p
    rw [mul_div_cancel₀ _ (sub_pos.mpr hh).ne']
    ring
  refine ⟨P,fun e => ?_⟩
  have he : score m (P.minus e) = c := by
    rw [score,hp,(P.roots e).2]; exact hs
  rw [margin,he,sub_pos]
  exact (cutoff_upper n hγ _).trans_lt (lt_add_one _)

end Pair
end CLRT.Plug
