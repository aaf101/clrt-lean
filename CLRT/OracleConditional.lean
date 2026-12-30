module

public import CLRT.OracleAngularLimitDefs
public import CLRT.FirstLimitCritical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact conditional acceptance probability

In Appendix `sec:dirproof` the projected normal coordinate and the
squared length of the residual are independent for each fixed line.
Rotate the line to the first coordinate, retaining the shifted means,
then integrate the exact acceptance inequality over this coordinate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace CLRT.Oracle
open Conditional (gaussian)

variable {k n : ℕ}

private theorem aligned_decomposition (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    ∃ H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1), ∀ S,
      colDot v S = rotate H S 0 ∧
      perp v S = colSq (fun i => rotate H S ((0 : Fin (n+1)).succAbove i)) := by
  have he : colSq v = colSq (Pi.single (0 : Fin (n+1)) 1) := by
    rw [hv]
    simp [colSq,Pi.single_apply,ite_pow]
  obtain ⟨H,hH⟩ := rotate_exists _ _ he
  refine ⟨H,fun S => ?_⟩
  have hd : colDot v S = rotate H S 0 := by
    rw [← rotate_dot H,hH]
    simp [colDot,Pi.single_apply,ite_mul]
  have hs : colSq (rotate H S) = colSq S := by
    simpa [colDot,colSq,sq] using rotate_dot H S S
  refine ⟨hd,?_⟩
  rw [perp,hd,← hs]
  unfold colSq
  rw [Fin.sum_univ_succAbove (fun i => rotate H S i ^ 2) 0,add_sub_cancel_left]

/-- Appendix `sec:dirproof`. A shifted Gaussian's signed projection on a
unit vector is independent of the squared length of the perpendicular
component. This holds for an arbitrary mean, including off the line. -/
theorem projected_pair_law (v m : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian m).map (fun S => (colDot v S, perp v S)) =
      (gaussianReal (colDot v m) 1).prod ((gaussian m).map (perp v)) := by
  obtain ⟨H,h⟩ := aligned_decomposition v hv
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let μ := gaussianReal (rotate H m 0) 1
  let ν := gaussian (fun i => rotate H m ((0 : Fin (n+1)).succAbove i))
  have hr : MeasurePreserving (rotate H) (gaussian m) (gaussian (rotate H m)) :=
    ⟨rotate_measurable H,rotate_shift H m⟩
  have he : MeasurePreserving e (gaussian (rotate H m)) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
      (fun i => gaussianReal (rotate H m i) 1) 0
  have hp := he.comp hr
  have hs : Measurable (colSq (ι := Fin n)) := by unfold colSq; fun_prop
  have h₁ : (fun S => (colDot v S,perp v S)) =
      Prod.map id colSq ∘ (e ∘ rotate H) :=
    funext fun S => Prod.ext (h S).1 (h S).2
  have h₂ : perp v = colSq ∘ (Prod.snd ∘ (e ∘ rotate H)) := funext fun S => (h S).2
  have hd : (gaussian m).map (perp v) = ν.map colSq := by
    rw [h₂,← Measure.map_map hs (measurable_snd.comp hp.measurable),
      (measurePreserving_snd.comp hp).map_eq]
  rw [h₁,← Measure.map_map (measurable_id.prodMap hs) hp.measurable,hp.map_eq,
    ← Measure.map_prod_map _ _ measurable_id hs,Measure.map_id,hd,(h m).1]

private theorem normal_interval (m y : ℝ) :
    (∫ x, (if x^2 ≤ y then (1:ℝ) else 0) ∂gaussianReal m 1) =
      FirstOrder.miss (Real.sqrt y) m := by
  rw [FirstOrder.miss_eq_prob]
  rcases le_or_gt 0 y with hy|hy
  · rw [← integral_indicator_one measurableSet_Icc]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [Set.indicator,mem_Icc,← abs_le,Real.le_sqrt (abs_nonneg _) hy,sq_abs,Pi.one_apply]
  · have : NullSingletonClass (gaussianReal m 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hf (x : ℝ) : ¬ x^2 ≤ y := (hy.trans_le (sq_nonneg x)).not_ge
    simp [hf,Real.sqrt_eq_zero_of_nonpos hy.le,measureReal_def]

private theorem shifted_pair (v m : Fin (n+1) → ℝ) (hv : colSq v = 1) :
    (gaussian m).map (fun S => (colDot v S,perp v S)) =
      ((gaussianReal (colDot v m) 1).prod (gaussian 0)).map
        (Prod.map id (fun s => perp v (m+s))) := by
  have hp : Measurable (perp v) := by unfold perp colSq colDot; fun_prop
  have hs : Measurable (fun s => m + s) := measurable_const.add measurable_id
  have hm : (gaussian m).map (perp v) =
      (gaussian 0).map (fun s => perp v (m+s)) := by
    rw [← shifted_gaussian m,Measure.map_map hp hs]
    rfl
  rw [projected_pair_law v m hv,hm,← Measure.map_prod_map _ _ measurable_id
    (show Measurable (fun s => perp v (m+s)) from hp.comp hs),Measure.map_id]

/-- Appendix `sec:dirproof`. Integrate a squared threshold that depends
on the residual alone. Negative thresholds have zero probability because
the projected normal has no atom at the zero square-root cutoff. -/
theorem projected_interval (v m : Fin (n+1) → ℝ) (hv : colSq v = 1)
    (B : ℝ → ℝ) (hB : Measurable B) :
    (∫ S, (if colDot v S ^ 2 ≤ B (perp v S) then (1:ℝ) else 0) ∂gaussian m) =
      ∫ s, FirstOrder.miss (Real.sqrt (B (perp v (m+s)))) (colDot v m) ∂gaussian 0 := by
  let μ := gaussianReal (colDot v m) 1
  let ν := gaussian (0 : Fin (n+1) → ℝ)
  let F : ℝ × ℝ → ℝ := fun p => if p.1^2 ≤ B p.2 then 1 else 0
  have hf : Measurable F :=
    Measurable.ite (measurableSet_le (measurable_fst.pow_const _) (hB.comp measurable_snd))
      measurable_const measurable_const
  have hd : Measurable (fun S => (colDot v S,perp v S)) := by
    unfold perp colSq colDot
    fun_prop
  let D := Prod.map (id : ℝ → ℝ) (fun s => perp v (m+s))
  have hD : Measurable D := by
    apply measurable_id.prodMap
    unfold perp colSq colDot
    fun_prop
  have hi : Integrable (fun p => F (D p)) (μ.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' (hf.comp hD).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [F]
    split <;> simp
  change (∫ S, F (colDot v S,perp v S) ∂gaussian m) = _
  rw [← integral_map_of_stronglyMeasurable hd hf.stronglyMeasurable,shifted_pair v m hv]
  change (∫ p, F p ∂(μ.prod ν).map D) = _
  rw [integral_map_of_stronglyMeasurable hD hf.stronglyMeasurable,integral_prod_symm _ hi]
  exact integral_congr_ae (ae_of_all _ fun s => normal_interval (colDot v m) (B (perp v (m+s))))

private theorem dot_line (T S : Fin k → ℝ) :
    colDot (lineUnit T) S = colDot S T / Real.sqrt (colSq T) := by
  simp only [lineUnit,colDot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Equation `eq:boundary`, written in terms of the signed projection
onto the observed line, for the comparison in `sec:dirproof`. -/
theorem line_acceptance (S T : Fin k → ℝ) (ht : 0 < colSq T) {c : ℝ} (hc : 0 < c) :
    lrStatistic (colSq S) (colSq T) (colDot S T) ≤ c ↔
      colDot (lineUnit T) S ^ 2 ≤ c * (1 - perp (lineUnit T) S / (colSq T+c)) := by
  have hy : colDot (lineUnit T) S ^ 2 = colDot S T ^ 2 / colSq T := by
    rw [dot_line,div_pow,Real.sq_sqrt ht.le]
  rw [lr_le_iff _ _ _ _ hc,acceptance_iff _ _ _ _ _ (perp (lineUnit T) S) ht hc hy rfl,
    ← le_sub_iff_add_le,div_le_iff₀ hc,mul_comm c]

private theorem projected_sign (T u : Fin k → ℝ) (a z : ℝ) :
    FirstOrder.miss z (colDot (lineUnit T) (a • u)) = FirstOrder.miss z (a * cosLine u T) := by
  have hd : colDot (a • u) T = a * colDot u T := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [dot_line,hd,cosLine,mul_div_assoc]
  rcases le_total 0 (colDot u T) with hh|hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh,neg_div,mul_neg,FirstOrder.miss_even]

private theorem conditional_indicator (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (S T : Fin (n+2) → ℝ) (ht : 0 < colSq T) :
    let c := knownCritical n α (colSq T)
    1 - (asTest (knownRule n hα) (n+2)).reject (S,T) =
      if colDot (lineUnit T) S ^ 2 ≤ c * (1 - perp (lineUnit T) S / (colSq T+c))
      then 1 else 0 := by
  intro c
  have hc : 0 < c := FirstOrder.cutoff_positive (n+1) hα _
  rw [knownRule,clrt_reject]
  split
  · rename_i h
    rw [ite_eq_right (mt (line_acceptance S T ht hc).mpr h.not_ge),sub_self]
  · rename_i h
    rw [ite_eq_left ((line_acceptance S T ht hc).mp (le_of_not_gt h)),sub_zero]

/-- Appendix `sec:dirproof`. Conditional on a fixed nonzero second
column, the CLRT acceptance probability is the Gaussian average of
the projected interval probabilities at the residual-dependent radii.
This identity includes residuals with nonpositive squared threshold. -/
theorem cond_miss_eq (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (a : ℝ)
    (u T : Fin (n+2) → ℝ) (ht : 0 < colSq T) :
    1 - (∫ S, (asTest (knownRule n hα) (n+2)).reject (S,T) ∂gaussian (a • u)) =
      ∫ s, FirstOrder.miss (Real.sqrt (knownCritical n α (colSq T) *
        (1 - perp (lineUnit T) (a • u + s) / (colSq T + knownCritical n α (colSq T)))))
        (a * cosLine u T) ∂gaussian 0 := by
  let τ := asTest (knownRule n hα) (n+2)
  let c := knownCritical n α (colSq T)
  let B := fun d => c * (1 - d / (colSq T + c))
  have hi : Integrable (fun S => τ.reject (S,T)) (gaussian (a • u)) :=
    (show Test (Fin (n+2) → ℝ) from ⟨fun S => τ.reject (S,T),
      τ.measurable.comp (measurable_id.prodMk measurable_const),fun S => τ.bounds (S,T)⟩).integrable _
  have hc : (∫ _ : Fin (n+2) → ℝ, (1 : ℝ) ∂gaussian (a • u)) = 1 := by simp
  calc
    _ = ∫ S, 1 - τ.reject (S,T) ∂gaussian (a • u) := by
      rw [integral_sub (integrable_const _) hi,hc]
    _ = ∫ S, (if colDot (lineUnit T) S ^ 2 ≤ B (perp (lineUnit T) S) then (1:ℝ) else 0)
        ∂gaussian (a • u) :=
      integral_congr_ae (ae_of_all _ fun S => conditional_indicator n hα S T ht)
    _ = _ := by
      rw [projected_interval _ _ (lineUnit_unit T ht) B (by unfold B; fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun s => projected_sign T u a (Real.sqrt
        (B (perp (lineUnit T) (a • u + s)))))

end CLRT.Oracle
