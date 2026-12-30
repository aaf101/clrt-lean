module

public import CLRT.UpperStripDefs
public import CLRT.SwapLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From weighted added rejection to disagreement

In Appendix `sec:logproof` a positive change in rejection can occur
only on CLRT acceptance. There the upper Gram eigenvalue bounds the
linear log likelihood term. Completing a square trades this term for
the available exponential moment in q, uniformly over the sphere.
Weak improvement controls the removed rejection by the added rejection.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace CLRT.Upper
open Rates FirstOrder

variable {k n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates}

private theorem linear_bound {a b R : ℝ} (hR : 0 < R) (he : a^2 + b^2 = R^2)
    (u S T : Fin k → ℝ) (hu : colSq u = 1) :
    ((colDot (a • u) S + colDot (b • u) T)/R)^2 ≤
      gramPlus (colSq S) (colSq T) (colDot S T) := by
  let v := fitColumn S T (a/R) (b/R)
  have hv : (a/R)^2 + (b/R)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,he,div_self (sq_pos_of_pos hR).ne']
  have hd : (colDot (a • u) S + colDot (b • u) T)/R = colDot u v := by
    simp only [colDot,v,fitColumn,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : colDot u v ^ 2 ≤ colSq u * colSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu,one_mul,show v = _ from rfl,fitColumn_sq] at hs
  rw [hd]
  exact hs.trans (gram_rayleigh_le _ _ _ _ _ hv)

private theorem square_bound {x R q c γ : ℝ} (hR : 0 < R) (hγ : 0 < γ)
    (hx : (x/R)^2 ≤ q+c) : x ≤ γ*q/2 + (γ*c/2 + R^2/(2*γ)) := by
  have h₁ := mul_le_mul_of_nonneg_left hx (sq_nonneg γ)
  have h₂ := sq_nonneg (γ * (x/R) - R)
  have h₃ : γ * (x/R) * R = γ*x := by field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2*γ by positivity)
  rw [mul_add,mul_add,mul_div_cancel₀ _ (show 2*γ ≠ 0 by positivity)]
  linarith only [h₁,h₂,h₃]

private def addition (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2))) :
    Test (Columns (n+2)) where
  reject := positive n hα ψ
  measurable := (ψ.measurable.sub (clrtLevel n hα).1.measurable).max measurable_const
  bounds p := ⟨le_max_right _ _,max_le
    ((sub_le_self _ ((clrtLevel n hα).1.bounds p).1).trans (ψ.bounds p).2) zero_le_one⟩

/-- Appendix `sec:logproof`. Weakly greater power implies that the
mass of all changed decisions is at most twice the mass of additions. -/
theorem disagreement_le_twice {ψ : Test (Columns (n+2))} (hw : feasible C n hα ψ)
    (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    disagreement (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
      2 * ∫ p, positive n hα ψ p ∂columnsLaw (a • u) (b • u) := by
  let P := columnsLaw (a • u) (b • u)
  let φ := (clrtLevel n hα).1
  have hi : Integrable (positive n hα ψ) P := (addition n hα ψ).integrable P
  have hj : Integrable (fun p => ψ.reject p - φ.reject p) P :=
    (ψ.integrable P).sub (φ.integrable P)
  have he (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right h,abs_of_nonpos h]; ring
  have hx (p) : |ψ.reject p - φ.reject p| =
      2 * positive n hα ψ p - (ψ.reject p - φ.reject p) := he _
  change disagreement P ψ φ ≤ 2 * ∫ p, positive n hα ψ p ∂P
  unfold disagreement
  simp_rw [hx]
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul,
    integral_sub (ψ.integrable P) (φ.integrable P)]
  exact sub_le_self _ (feasible_nonneg hw a b u hu)

private theorem acceptance_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (p : Columns (n+2)) (h : positive n hα ψ p ≠ 0) :
    gramPlus (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤
      colSq p.2 + knownCritical n α 0 := by
  have hl : lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤
      knownCritical n α (colSq p.2) := by
    by_contra! he
    have hh : (clrtLevel n hα).1.reject p = 1 := by
      change (asTest (knownRule n hα) (n+2)).reject (p.1,p.2) = _
      rw [knownRule,clrt_reject,ite_eq_left he]
    exact h (max_eq_right (sub_nonpos.mpr ((ψ.bounds p).2.trans_eq hh.symm)))
  have hc : knownCritical n α (colSq p.2) ≤ knownCritical n α 0 :=
    FirstOrder.cutoff_upper (n+1) hα _
  exact (sub_le_iff_le_add'.mp (hl.trans hc))

private theorem point_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) {a b R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ)
    (he : a^2 + b^2 = R^2) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) (p : Columns (n+2)) :
    positive n hα ψ p * expPair (a • u) (b • u) p ≤
      weighted n hα ψ γ p * Real.exp (γ*knownCritical n α 0/2 + R^2/(2*γ)) := by
  unfold weighted
  by_cases hp : positive n hα ψ p = 0
  · simp [hp]
  have hh := (linear_bound hR he u p.1 p.2 hu).trans (acceptance_bound n hα ψ p hp)
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (square_bound hR hγ hh))
    (le_max_right _ _)

theorem shifted_bound {ψ : Test (Columns (n+2))} {B γ : ℝ}
    (hi : Integrable (weighted n hα ψ γ) (columnsLaw 0 0))
    (hb : (∫ p, weighted n hα ψ γ p ∂columnsLaw 0 0) ≤ B)
    {a b R : ℝ} (hR : 0 < R) (hγ : 0 < γ) (he : a^2 + b^2 = R^2)
    (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    (∫ p, positive n hα ψ p ∂columnsLaw (a • u) (b • u)) ≤
      B * Real.exp (γ*knownCritical n α 0/2) * Real.exp (-((1-1/γ)/2)*R^2) := by
  let t := γ*knownCritical n α 0/2 + R^2/(2*γ)
  have hm : Integrable (fun p => positive n hα ψ p * expPair (a • u) (b • u) p)
      (columnsLaw 0 0) := (addition n hα ψ).mul_integrable (pair_integrable _ _)
  have h := integral_mono hm (hi.mul_const (Real.exp t)) (point_bound n hα ψ hR hγ he u hu)
  rw [integral_mul_const] at h
  have ht := pair_tilt (a • u) (b • u) (addition n hα ψ)
  rw [colSq_smul,colSq_smul,hu,mul_one,mul_one,he] at ht
  change (∫ p, (addition n hα ψ).reject p ∂columnsLaw (a • u) (b • u)) ≤ _
  rw [ht]
  apply le_trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  exact le_of_eq (congrArg (fun x => B * Real.exp x) (show -(R^2/2) + t =
    γ*knownCritical n α 0/2 + -((1-1/γ)/2)*R^2 by unfold t; ring))

/-- Appendix `sec:logproof`. Each admissible weight exponent produces
a finite-radius bound independent of the competitor and of the means
on the sphere. -/
theorem WeightedBound.D_bound (h : WeightedBound C n hα) {γ : ℝ}
    (hγ : γ ∈ Ioo (1:ℝ) (3/2)) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 < R →
      D C n hα R ≤ M * Real.exp (-((1-1/γ)/2)*R^2) := by
  obtain ⟨B,hB,hb⟩ := h γ hγ
  refine ⟨2 * (B * Real.exp (γ*knownCritical n α 0/2)),by positivity,?_⟩
  intro R hR
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  obtain ⟨hi,hb'⟩ := hb ψ hw
  apply (disagreement_le_twice hw a b u hu).trans
  rw [mul_assoc 2]
  exact mul_le_mul_of_nonneg_left
    (shifted_bound hi hb' hR (zero_lt_one.trans hγ.1) he u hu) (by norm_num)

private theorem choose_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ γ ∈ Ioo (1:ℝ) (3/2), 1/6 - ε < (1-1/γ)/2 := by
  have hc : ContinuousAt (fun t : ℝ => (1-1/t)/2) (3/2) := by
    fun_prop (disch := norm_num)
  have he : 1/6 - ε < (1-1/(3/2:ℝ))/2 := by linarith only [hε]
  have h : ∀ᶠ t in 𝓝[<] (3/2:ℝ), t ∈ Ioo (1:ℝ) (3/2) := Ioo_mem_nhdsLT (by norm_num)
  exact (h.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds he))).exists

/-- Appendix `sec:logproof`, upper half of the disagreement limit in
`eq:logpower`. Let the weight exponent approach 3/2 from below and
absorb the fixed constant in the remaining exponential margin. -/
theorem WeightedBound.D_upper (h : WeightedBound C n hα) : Swap.DUpper C n hα := by
  intro ε hε
  obtain ⟨γ,hγ,hg⟩ := choose_exponent hε
  obtain ⟨M,hM,hb⟩ := h.D_bound hγ
  have ht : Tendsto (fun R : ℝ => ((1-1/γ)/2 - (1/6-ε))*R^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (sub_pos.mpr hg)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop (Real.log M))]
    with R hR hr
  apply (hb R hR).trans
  rw [← Real.exp_log hM,← Real.exp_add,Real.exp_le_exp]
  linarith only [hr]

end CLRT.Upper
