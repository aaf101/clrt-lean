module
public import CLRT.GivenQAverage
public import CLRT.GivenQUntied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Strict quadratic contrast for the q comparison (`prop:conditional`). -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.GivenQ
open Conditional (gaussian)
open FirstOrder
variable {k n : ℕ} {α c q : ℝ}

private theorem score_le (hc : 0 < c) (p : Columns k) :
    form c p ≤ c ↔ lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ c := by
  rw [form,div_le_iff₀ (add_pos_of_nonneg_of_pos (nonneg _) hc),lr_le_iff_det _ _ _ _ hc]
  constructor <;> intro h <;> linarith

private theorem equality (hc : 0 < c) (p : Columns k) (he : form c p = c) :
    lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) = c := by
  rw [form,div_eq_iff (add_pos_of_nonneg_of_pos (nonneg _) hc).ne'] at he
  have hp : 0 ≤ colSq p.2 + 2*c - colSq p.1 := by
    apply nonneg_of_mul_nonneg_right _ hc
    linarith only [he,sq_nonneg (colDot p.1 p.2),sq_nonneg c]
  rw [lrStatistic,gramPlus,show (colSq p.1 - colSq p.2)^2 + 4*colDot p.1 p.2 ^ 2 =
      (colSq p.2 + 2*c - colSq p.1)^2 by linarith only [he],Real.sqrt_sq hp]
  ring

private theorem sign (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) :
    0 ≤ diff ψ (clrtLevel n hα).1 p *
      (knownCritical n α (colSq p.2) - score (knownCritical n α) p) := by
  have hc : 0 < knownCritical n α (colSq p.2) := cutoff_positive (n+1) hα _
  have hx := score_le hc p
  rw [diff,score,show (clrtLevel n hα).1.reject p =
    (if knownCritical n α (colSq p.2) < lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2)
    then 1 else 0) from clrt_reject (knownCritical_measurable n hα) p.1 p.2]
  split
  · rename_i hr
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ψ.bounds p).2)
      (sub_nonpos.mpr (lt_of_not_ge (mt hx.mp hr.not_ge)).le)
  · rename_i hr
    exact mul_nonneg (sub_nonneg.mpr (ψ.bounds p).1) (sub_nonneg.mpr (hx.mpr (le_of_not_gt hr)))

/-- A distinct global dominator must have a strictly negative integral
when its signed change is weighted by the conditional quadratic score. -/
theorem strict (C : Coordinates) (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    {ψ : Test (Columns (n+2))}
    (hd : Dominates (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ (clrtLevel n hα).1) :
    (∫ p, diff ψ (clrtLevel n hα).1 p * score (knownCritical n α) p ∂columnsLaw 0 0) < 0 := by
  let φ := (clrtLevel n hα).1
  let W := knownCritical n α
  have hm := knownCritical_measurable n hα
  have hp (q) : 0 < W q := cutoff_positive (n+1) hα q
  have hb (q) : W q ≤ W 0 := cutoff_upper (n+1) hα q
  have hs : CondSimilar α ψ := Rates.feasible_similar (C:=C) (hα:=hα) hd.1
  have hφ : CondSimilar α φ := known_clrt_condSimilar n hα
  obtain ⟨hi,he⟩ := center hs hφ hm hp hb
  have hj := (score_int (k:=n+2) hm hp).bdd_mul (c:=1)
    (diff_meas ψ φ).aestronglyMeasurable (ae_of_all _ (diff_bound ψ φ))
  let G := fun p => diff ψ φ p * (W (colSq p.2) - score W p)
  have hG : Integrable G (columnsLaw 0 0) := by
    simpa only [G,mul_sub] using! hi.sub hj
  have hge : 0 ≤ᵐ[columnsLaw 0 0] G := ae_of_all _ (sign n hα ψ)
  have h₁ : 0 < ∫ p, G p ∂columnsLaw 0 0 := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hge) ?_
    intro hzero
    have h₀ := (integral_eq_zero_iff_of_nonneg_ae hge hG).mp hzero.symm
    have ha : ψ.reject =ᵐ[columnsLaw 0 0] φ.reject := by
      filter_upwards [h₀,untied n hα] with p hh ht
      have hne : W (colSq p.2) - score W p ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (mt (equality (hp _) p) ht))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hne)
    apply dominance_requires_disagreement C hd
    have hmeas : MeasurableSet {p : Columns (n+2) | ψ.reject p = φ.reject p} :=
      measurableSet_eq_fun ψ.measurable φ.measurable
    exact (Measure.ae_ae_comm (p:=fun s t => ψ.reject (s,t) = φ.reject (s,t)) hmeas).mp
      (Measure.ae_ae_of_ae_prod ha)
  simp only [G,mul_sub] at h₁
  rw [integral_sub hi hj,he] at h₁
  exact sub_pos.mp h₁
end CLRT.GivenQ
