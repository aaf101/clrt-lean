module
public import CLRT.AnnulusTailExterior
public import CLRT.AnnulusCriticalTaylor
public import CLRT.AnnulusQTriangular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Real WithLp
namespace CLRT.Annulus.Tail
open Conditional (gaussian)
open FirstOrder

variable {n k J : ℕ} {α a M R δ B : ℝ} {W : ℝ → ℝ}

variable {K : Columns (n+2) → ℝ} {m : ℕ} {A : ℝ}


variable {ν : ℕ} {P : ℕ → ℝ → ℝ}

theorem negative_radial (D : ℕ) (hr : ∀ j ≤ J, RegularProfile ν (P j)) (hB : 0 < B) :
    RadialWeight (fun r => max (-tapered J D P B r) 0) :=
  positive_radial ((taper_smooth _).continuous.mul
    (assembled_continuous (fun i hi => (hr i hi).smooth.continuous) B)).neg
    (R := 2*B^D) fun r hx => by
      rw [tapered_zero J D P hB hx.le, neg_zero]

theorem tapered_bound (D : ℕ) (hr : ∀ j ≤ J, RegularProfile ν (P j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ B ≥ (1:ℝ), ∀ r : ℝ, |tapered J D P B r| ≤ M := by
  have he (i : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ t, i ≤ J → |P i t| ≤ K := by
    by_cases hi : i ≤ J
    · obtain ⟨K,hK,hk⟩ := Critical.bounded (hr i hi)
      exact ⟨K,hK,fun t _ => hk t⟩
    exact ⟨1,one_pos,fun _ h => (hi h).elim⟩
  choose K hK hk using he
  have hn : 0 ≤ ∑ i ∈ Finset.range (J+1), K i := Finset.sum_nonneg fun i _ => (hK i).le
  refine ⟨(∑ i ∈ Finset.range (J+1), K i) + 1, by positivity, ?_⟩
  intro B hB r
  rw [tapered,abs_mul,abs_of_nonneg (taper_range _ _).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (taper_range _ _).2).trans
  apply le_add_of_le_of_nonneg _ zero_le_one
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have h1 : 1 ≤ B^2 := one_le_pow₀ hB
  have hv : 1/B^2 ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (one_pos.trans_le h1)).mpr h1⟩
  rw [abs_mul,abs_of_nonneg (pow_nonneg hv.1 i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)).trans
    (hk i _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem tapered_support (D : ℕ) (hr : ∀ j ≤ J, RegularProfile ν (P j))
    (hB : 0 < B) {r : ℝ} (hr' : tapered J D P B r ≠ 0) : r ∈ Icc B (2*B^D) := by
  constructor
  · by_contra! h
    apply hr'
    have hz : assembled J P B (r/B) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [(hr i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).left _ ((div_le_one hB).mpr h.le),
        mul_zero]
    rw [tapered,hz,mul_zero]
  · exact le_of_not_gt fun h => hr' (tapered_zero _ _ _ hB h.le)

theorem Q_tapered_exterior (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (N D : ℕ) (hD : 1 ≤ D)
    (hr : ∀ j ≤ J, RegularProfile ν (P j)) :
    ∀ᶠ B : ℝ in atTop, ∀ E : Set (Columns (n+2)), MeasurableSet E →
      (∀ p ∈ E, (log B)^2 ≤ colSq p.1 ∨ strength p.2 ≤ B/2 ∨ 4*B^D ≤ strength p.2) →
      (∫ p in E, cost (quadratic (fun r => max (tapered J D P B r) 0)) α p
        ∂reference (n+2)) ≤ 1/B^N := by
  obtain ⟨M,hM,hm⟩ := tapered_bound D hr
  filter_upwards [Q_exterior n hα N D hD hM,eventually_ge_atTop (1:ℝ)] with B h hB
  have hb := one_pos.trans_le hB
  apply h _ (tapered_radial (fun i hi => (hr i hi).smooth.continuous) D hb)
  · exact fun r _ => max_le ((le_abs_self _).trans (hm B hB r)) hM.le
  intro r _ hr'
  exact tapered_support D hr hb (fun hx => hr' (by rw [hx,max_self]))

theorem absorb_clip {C : ℝ} (hC : 0 < C) (N D : ℕ) (hν : 0 < ν)
    (hp : P 0 = profile ν bump) (hr : ∀ j ≤ J, RegularProfile ν (P j)) (m : ℕ) :
    ∀ᶠ B : ℝ in atTop, C * (∫ r in Ioi (0:ℝ), max (-tapered J D P B r) 0 * r^m) ≤ 1/B^N := by
  obtain ⟨K,_,hk⟩ := (critical_clipping hν hp hr D).2.2 m (N+1)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C*K)] with B hB hl
  have hb := one_pos.trans_le hB
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk B hB)) hC.le).trans
  rw [←mul_div_assoc,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hb.le N)]

theorem Q_tapered_clip (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (N D : ℕ) (hν : 0 < ν)
    (hp : P 0 = profile ν bump) (hr : ∀ j ≤ J, RegularProfile ν (P j)) :
    ∀ᶠ B : ℝ in atTop,
      (∫ p, cost (quadratic (fun r => max (-tapered J D P B r) 0)) α p
        ∂reference (n+2)) ≤ 1/B^N := by
  obtain ⟨C,hC,h⟩ := Q_radial n hα
  filter_upwards [absorb_clip hC N D hν hp hr (n+3),eventually_gt_atTop (0:ℝ)] with B he hB
  exact (h _ (negative_radial D hr hB)).2.trans he

end CLRT.Annulus.Tail

