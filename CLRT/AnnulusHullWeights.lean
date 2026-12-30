module

public import CLRT.AnnulusHullConvolution
public import CLRT.AnnulusExpandIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite weighting of the annulus contrasts in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
variable {J : ℕ}

open MeasureTheory

/-- A small expansion identity needed to combine the finitely many
correction profiles in `sec:rapid`, F.2. -/
theorem Expansion.mix_assembled (n J : ℕ) (a B : ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ J, RegularBump (f i)) (p : Expansion.Point) :
    Expansion.mix n a (assembled J f B) p =
      ∑ i ∈ range (J+1), (1/B^2)^i * Expansion.mix n a (f i) p := by
  have he (z : Expansion.Noise n) :
      Expansion.kernel a (assembled J f B) p z =
      ∑ i ∈ range (J+1), (1/B^2)^i * Expansion.kernel a (f i) p z := by
    simp only [Expansion.kernel,Expansion.base,assembled,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (i : ℕ) (hit : i ∈ range (J+1)) :=
    (Expansion.mix_integrable n a (Expansion.regular_supported
      (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hit)))) p).const_mul ((1/B^2)^i)
  rw [Expansion.mix,funext he,integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem Expansion.A_assembled (n J : ℕ) (α a B : ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ J, RegularBump (f i)) (x w : ℝ) :
    Expansion.A n α a (assembled J f B) B x w =
      ∑ i ∈ range (J+1), (1/B^2)^i * Expansion.A n α a (f i) B x w := by
  rw [Expansion.A,Expansion.mix_assembled n J a B f hf,Expansion.mix_assembled n J a B f hf,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm


variable {n : ℕ} {α z : ℝ} {G : ℝ → ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ}

private theorem first_expansion (h : ExpansionFamily J z (Expansion.A n α) G)
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ J, RegularBump (f i)) :
    Matches J (fun B x w => Expansion.A n α a (assembled J f B) B x w)
      (fun B x w => ∑ j ∈ range J, w^(j+1) *
        ∑ i ∈ range (J+1), (1/B^2)^i *
          ∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l (f i) x) := by
  let F := fun i B x w => (1/B^2)^i * Expansion.A n α a (f i) B x w
  let H := fun i B x w => (1/B^2)^i * ∑ j ∈ range J, w^(j+1) *
      ∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l (f i) x
  have hm (i : ℕ) (hi : i ∈ range (J+1)) : Matches J (F i) (H i) :=
    Matches.scale (show Matches J (Expansion.A n α a (f i))
      (fun B x w => ∑ j ∈ range J, w^(j+1) *
        ∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l (f i) x) from
      h.estimate a ha (f i) (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) i
  obtain ⟨C,hC,ht⟩ := matches_sum _ hm
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with B hB x hx w hw
  have he : (∑ i ∈ range (J+1), H i B x w) =
      ∑ j ∈ range J, w^(j+1) * ∑ i ∈ range (J+1), (1/B^2)^i *
        ∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l (f i) x := by
    simp only [H,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [Expansion.A_assembled n J α a B f hf,← he]
  exact hB x hx w hw


/-- `sec:rapid`, F.2. The correction of order i enters the term of order l
through the differential operator indexed by l−i. -/
def collected (S : Finset ℝ) (f : ℝ → ℕ → ℝ → ℝ)
    (G : ℝ → ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ) (j l : ℕ) (x : ℝ) :=
  ∑ a ∈ S, ∑ i ∈ range (l+1), G a j (l-i) (f a i) x

private theorem collected_expansion (h : ExpansionFamily J z (Expansion.A n α) G)
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ J, RegularBump (f i)) :
    Matches J (fun B x w => Expansion.A n α a (assembled J f B) B x w)
      (fun B x w => ∑ j ∈ range J, w^(j+1) *
        ∑ l ∈ range (J+1), (1/B^2)^l *
          ∑ i ∈ range (l+1), G a (j+1) (l-i) (f i) x) := by
  apply (first_expansion h a ha f hf).trans
  apply matches_sum (F:=fun j B x w => w^(j+1) *
    ∑ i ∈ range (J+1), (1/B^2)^i *
      ∑ l ∈ range (J+1), (1/B^2)^l * G a (j+1) l (f i) x)
    (G:=fun j B x w => w^(j+1) *
      ∑ l ∈ range (J+1), (1/B^2)^l *
        ∑ i ∈ range (l+1), G a (j+1) (l-i) (f i) x)
  intro j _
  exact (matches_convolution J (fun i l => G a (j+1) l (f i))
    (fun i hi l _ => ((h.diff _ _ _).regular (hf i hi)).smooth.continuous)).angular (j+1)

theorem ExpansionFamily.weighted (h : ExpansionFamily J z (Expansion.A n α) G)
    (S : Finset ℝ) (hs : ∀ a ∈ S, 0 < a)
    (f : ℝ → ℕ → ℝ → ℝ) (hf : ∀ a ∈ S, ∀ i ≤ J, RegularBump (f a i)) :
    Matches J (fun B x w => ∑ a ∈ S, Expansion.A n α a (assembled J (f a) B) B x w)
      (fun B x w => ∑ j ∈ range J, w^(j+1) *
        ∑ l ∈ range (J+1), (1/B^2)^l * collected S f G (j+1) l x) := by
  let U := fun a B x w => ∑ j ∈ range J, w^(j+1) *
    ∑ l ∈ range (J+1), (1/B^2)^l *
      ∑ i ∈ range (l+1), G a (j+1) (l-i) (f a i) x
  have hm (a : ℝ) (ha : a ∈ S) : Matches J
      (fun B x w => Expansion.A n α a (assembled J (f a) B) B x w) (U a) :=
    collected_expansion h a (hs a ha).le (f a) (hf a ha)
  obtain ⟨C,hC,ht⟩ := matches_sum _ hm
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with B hB x hx w hw
  have he : (∑ a ∈ S, U a B x w) =
      ∑ j ∈ range J, w^(j+1) *
        ∑ l ∈ range (J+1), (1/B^2)^l * collected S f G (j+1) l x := by
    simp only [U,collected,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← he]
  exact hB x hx w hw

end CLRT.Annulus
