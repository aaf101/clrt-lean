module

public import CLRT.AnnulusProfileRegular
public import CLRT.AnnulusProfileCost
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Triangular construction at the critical level in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open MeasureTheory
variable {ν J : ℕ}

private def criticalSeq (ν : ℕ) (A : ℕ → ℝ → ℝ) (G : ℕ → (ℝ → ℝ) → ℝ → ℝ)
    (l : ℕ) : ℝ → ℝ :=
  profile ν (fun x => A l x +
    ∑ j : Fin l, G (l-j.val) (criticalSeq ν A G j.val) x)
termination_by l
decreasing_by exact j.isLt

private def uncanceled (A : ℕ → ℝ → ℝ) (G : ℕ → (ℝ → ℝ) → ℝ → ℝ)
    (P : ℕ → ℝ → ℝ) (l : ℕ) (x : ℝ) :=
  A l x + ∑ j ∈ range l, G (l-j) (P j) x

private theorem criticalSeq_step (ν : ℕ) (A : ℕ → ℝ → ℝ)
    (G : ℕ → (ℝ → ℝ) → ℝ → ℝ) (l : ℕ) :
    criticalSeq ν A G l = profile ν (uncanceled A G (criticalSeq ν A G) l) := by
  rw [criticalSeq]
  congr 1
  ext x
  rw [uncanceled,Fin.sum_univ_eq_sum_range (fun j => G (l-j) (criticalSeq ν A G j) x)]


private theorem uncanceled_regular (hν : 0 < ν) (A : ℕ → ℝ → ℝ)
    (hA : ∀ i ≤ J, RegularBump (A i)) (G : ℕ → (ℝ → ℝ) → ℝ → ℝ)
    (hG : ∀ i, 0 < i → i ≤ J → ∀ f, RegularProfile ν f → RegularProfile (ν+2) (G i f))
    (l : ℕ) (hl : l ≤ J) :
    RegularProfile (ν+2) (uncanceled A G (criticalSeq ν A G) l) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    apply ((hA l hl).profile_class (ν+2)).add
    apply regular_profile_sum (ν+2) (range l) (f:=fun j => G (l-j) (criticalSeq ν A G j))
    intro j hj
    have ht := Finset.mem_range.mp hj
    apply hG _ (Nat.sub_pos_of_lt ht) ((Nat.sub_le _ _).trans hl)
    rw [criticalSeq_step]
    exact (ih j ht (ht.le.trans hl)).profile hν

/-- `sec:rapid`, F.3. Solve the triangular recurrence by integration of
the Euler equation. Each earlier term feeds back with two additional
powers of decay, so the inverse preserves the required profile bounds. -/
theorem critical_profiles {ν J : ℕ} (hν : 0 < ν)
    (A : ℕ → ℝ → ℝ) (h₀ : A 0 = bump) (hA : ∀ i ≤ J, RegularBump (A i))
    (G : ℕ → (ℝ → ℝ) → ℝ → ℝ) (g₀ : G 0 = L ν)
    (hG : ∀ i, 0 < i → i ≤ J → ∀ f, RegularProfile ν f → RegularProfile (ν+2) (G i f)) :
    ∃ P : ℕ → ℝ → ℝ, P 0 = profile ν bump ∧ (∀ j ≤ J, RegularProfile ν (P j)) ∧
      ∀ l ≤ J, ∀ x > 0, A l x + ∑ j ∈ range (l+1), G (l-j) (P j) x = 0 := by
  have hr := uncanceled_regular hν A hA G hG
  refine ⟨criticalSeq ν A G,?_,?_,?_⟩
  · rw [criticalSeq_step]
    congr 1
    ext x
    simp [uncanceled,h₀]
  · intro j hj
    rw [criticalSeq_step]
    exact (hr j hj).profile hν
  intro l hl x hx
  rw [Finset.sum_range_succ,Nat.sub_self,g₀,← add_assoc,criticalSeq_step ν A G l,
    L_profile hν (hr l hl).smooth.continuous hx]
  exact add_neg_cancel _


/-- `sec:rapid`, F.3. Arbitrarily high algebraic decay survives clipping
with a taper of any fixed polynomial radius, with any specified radial
volume power. The clipped weights satisfy the radial comparison hypotheses. -/
theorem critical_clipping (hν : 0 < ν) {P : ℕ → ℝ → ℝ}
    (hp : P 0 = profile ν bump) (hr : ∀ j ≤ J, RegularProfile ν (P j)) (M : ℕ) :
    (∀ B : ℝ, 0 < B → RadialWeight (fun r => max (tapered J M P B r) 0)) ∧
    (∀ j : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ), ∀ r : ℝ,
      max (-tapered J M P B r) 0 ≤ K/(B^2)^(j+1)) ∧
    ∀ m N : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ B ≥ (1:ℝ),
      |∫ r in Ioi (0:ℝ), max (-tapered J M P B r) 0 * r^m| ≤ K/B^N := by
  have hn (x : ℝ) : 0 ≤ P 0 x := by rw [hp]; exact profile_bump_nonneg ν x
  have ht (i : ℕ) (hi : i < J) : Relative (P 0) (P (i+1)) := by
    rw [hp]
    exact (hr _ hi).relative hν
  refine ⟨fun B hB => tapered_radial (fun j hj => (hr j hj).smooth.continuous) M hB,
    ?_,clipped_integral hn ht M⟩
  intro j
  obtain ⟨K,hK,h⟩ := clip_bound hn ht j
  exact ⟨K,hK,fun B hB r =>
    (clipping_scale (taper_range _ _) _).trans (h _ hB (r/B))⟩

end CLRT.Annulus
