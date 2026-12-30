module

public import CLRT.FirstLimitBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-nuisance limit of the CLRT acceptance profile

For `prop:firstorder`, couple all second columns using one draw of the
Gaussian noise. Divide both sides of the acceptance inequality by b².
The scaled second column converges to u, for either sign of b. The
limiting decision is the two-sided projection test except on its
Gaussian null boundary.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace CLRT.FirstOrder

open Conditional (gaussian)

variable {n k : ℕ} {α : ℝ} {ι : Type*} {l : Filter ι} {b : ι → ℝ}

private theorem rescaled_decision (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (S T : Fin (n+1) → ℝ) {d : ℝ} (hd : d ≠ 0) :
    let c := cutoff hα n (colSq T)
    let v := d • T
    (asTest (levelRule hα n) (n+1)).reject (S,T) =
      if c * (colSq v + d^2*(c-colSq S)) < colDot S v ^ 2 then 1 else 0 := by
  intro c v
  have hz : colDot S v = d * colDot S T := by
    simp only [colDot,v,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h : c < lrStatistic (colSq S) (colSq T) (colDot S T) ↔
      c * (colSq v + d^2*(c-colSq S)) < colDot S v ^ 2 := by
    rw [← not_le,lr_le_iff_det _ _ _ _ (cutoff_positive n hα _),not_le,hz,mul_pow]
    unfold v
    rw [colSq_smul]
    convert (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hd)).symm using 2
    ring
  rw [level_reject]
  exact if_congr h rfl rfl


private theorem limit_scaled_column (u t : Fin k → ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun j => |b j|) l atTop) :
    let T := fun j => b j • u + t
    Tendsto (fun j => (b j)⁻¹) l (𝓝 0) ∧
    Tendsto (fun j => (b j)⁻¹ • T j) l (𝓝 u) ∧
    Tendsto (fun j => colSq (T j)) l atTop := by
  intro T
  have hi : Tendsto (fun j => (b j)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv,Real.norm_eq_abs]
    exact tendsto_inv_atTop_zero.comp hb
  have hn : ∀ᶠ j in l, b j ≠ 0 :=
    (hb.eventually (eventually_gt_atTop 0)).mono (fun _ h => abs_pos.mp h)
  have hv : Tendsto (fun j => (b j)⁻¹ • T j) l (𝓝 u) := by
    have h := (hi.smul (tendsto_const_nhds (x := t))).const_add u
    rw [zero_smul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hn] with j hj
    rw [show T j = _ from rfl,smul_add,inv_smul_smul₀ hj]
  refine ⟨hi,hv,?_⟩
  have hc : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have hq := (hc.tendsto _).comp hv
  rw [hu] at hq
  refine ((hb.atTop_mul_atTop₀ hb).atTop_mul_pos zero_lt_one hq).congr' ?_
  filter_upwards [hn] with j hj
  simp only [Function.comp_apply,colSq_smul,← sq,sq_abs]
  field_simp


private theorem limit_decision (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (u S t : Fin (n+1) → ℝ)
    (hu : colSq u = 1) (hb : Tendsto (fun j => |b j|) l atTop)
    (hn : (colDot u S)^2 ≠ (zStar hα)^2) :
    Tendsto (fun j => (asTest (levelRule hα n) (n+1)).reject (S,b j • u + t))
      l (𝓝 ((Oracle.oracle u (zStar hα)).reject (S,t))) := by
  let T := fun j => b j • u + t
  let v := fun j => (b j)⁻¹ • T j
  let c := fun j => cutoff hα n (colSq (T j))
  obtain ⟨hi,hv,hq⟩ := limit_scaled_column u t hu hb
  have hc : Tendsto c l (𝓝 (zStar hα ^ 2)) := (cutoff_limit n hα).comp hq
  have hx : Continuous (colSq (ι := Fin (n+1))) := by unfold colSq; fun_prop
  have hz : Continuous (colDot S) := by unfold colDot; fun_prop
  have h₁ : Tendsto (fun j => c j * (colSq (v j) + ((b j)⁻¹)^2*(c j-colSq S)))
      l (𝓝 (zStar hα ^ 2)) := by
    have h := hc.mul (((hx.tendsto _).comp hv).add ((hi.pow 2).mul (hc.sub_const (colSq S))))
    simpa only [v,T,Function.comp_apply,hu,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_one] using h
  have h₂ : Tendsto (fun j => colDot S (v j)^2) l (𝓝 ((colDot u S)^2)) := by
    have he : colDot u S = colDot S u := by simp [colDot,mul_comm]
    rw [he]
    exact ((hz.tendsto _).comp hv).pow 2
  have h₃ : zStar hα < |colDot u S| ↔ zStar hα ^ 2 < (colDot u S)^2 := by
    rw [← sq_lt_sq₀ (zStar_spec hα).1.le (abs_nonneg _),sq_abs]
  refine tendsto_const_nhds.congr' ?_
  rcases hn.lt_or_gt with h|h
  · filter_upwards [hb.eventually (eventually_gt_atTop 0),h₂.eventually_lt h₁ h] with j hj hlt
    rw [rescaled_decision n hα S (T j) (inv_ne_zero (abs_pos.mp hj))]
    exact (ite_eq_right (mt h₃.mp h.not_gt)).trans (ite_eq_right hlt.not_gt).symm
  · filter_upwards [hb.eventually (eventually_gt_atTop 0),h₁.eventually_lt h₂ h] with j hj hlt
    rw [rescaled_decision n hα S (T j) (inv_ne_zero (abs_pos.mp hj))]
    exact (ite_eq_left (h₃.mpr h)).trans (ite_eq_left hlt).symm


private theorem projection_off (u : Fin k → ℝ) (hu : colSq u = 1) (a z : ℝ) :
    ∀ᵐ p ∂columnsLaw (a • u) 0, (colDot u p.1)^2 ≠ z^2 := by
  have h : MeasurePreserving (colDot u) (gaussian (a • u)) (gaussianReal (colDot u (a • u)) 1) :=
    ⟨by unfold colDot; fun_prop,Oracle.projection_law u hu _⟩
  let P := gaussianReal (colDot u (a • u)) 1
  have : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
  have hn (r : ℝ) : ∀ᵐ x ∂P, x ≠ r := by
    rw [ae_iff]
    simp only [not_ne_iff]
    exact measure_singleton r
  have hs : ∀ᵐ x ∂P, x^2 ≠ z^2 := by
    filter_upwards [hn z,hn (-z)] with x h₁ h₂
    exact mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨h₁,h₂⟩)
  exact (h.comp measurePreserving_fst).quasiMeasurePreserving.ae hs

private theorem shift_second (ψ : Test Data) (a s : ℝ) (u : Fin k → ℝ) :
    meanPower ψ a s u =
      ∫ p, (asTest ψ k).reject (p.1,s • u + p.2) ∂columnsLaw (a • u) 0 := by
  have hs : MeasurePreserving (fun x => s • u + x) (gaussian 0) (gaussian (s • u)) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian _⟩
  have hm : MeasurePreserving (fun p => (p.1,s • u + p.2))
      (columnsLaw (a • u) 0) (columnsLaw (a • u) (s • u)) :=
    (MeasurePreserving.id _).prod hs
  rw [meanPower,← hm.map_eq]
  exact integral_map_of_stronglyMeasurable hm.measurable (asTest ψ k).measurable.stronglyMeasurable


/-- `prop:firstorder`. At every fixed real shift a, the CLRT acceptance
probability converges to the known-direction profile as |b| tends to
infinity. The sign of b need not stabilize. -/
theorem miss_limit (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (u : Fin (n+1) → ℝ)
    (hu : colSq u = 1) (a : ℝ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {b : ι → ℝ} (hb : Tendsto (fun j => |b j|) l atTop) :
    Tendsto (fun j => 1 - meanPower (levelRule hα n) a (b j) u)
      l (𝓝 (miss (zStar hα) a)) := by
  let φ := asTest (levelRule hα n) (n+1)
  let P := columnsLaw (a • u) 0
  let F := fun j (p : Columns (n+1)) => φ.reject (p.1,b j • u + p.2)
  have hm : ∀ᶠ j in l, AEStronglyMeasurable (F j) P :=
    Eventually.of_forall fun j =>
      (φ.measurable.comp (measurable_fst.prodMk
        (measurable_const.add measurable_snd))).aestronglyMeasurable
  have hr : ∀ᶠ j in l, ∀ᵐ p ∂P, ‖F j p‖ ≤ 1 := by
    refine Eventually.of_forall fun j => ae_of_all P fun p => ?_
    have h := φ.bounds (p.1,b j • u + p.2)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hl : ∀ᵐ p ∂P, Tendsto (fun j => F j p) l
      (𝓝 ((Oracle.oracle u (zStar hα)).reject p)) := by
    filter_upwards [projection_off u hu a (zStar hα)] with p hp
    exact limit_decision n hα u p.1 p.2 hu hb hp
  have h := (tendsto_integral_filter_of_dominated_convergence (fun _ => 1) hm hr
    (integrable_const _) hl).const_sub 1
  unfold P at h
  rw [Oracle.oracle_power u hu,sub_sub_cancel] at h
  simpa only [F,φ,shift_second] using h

end CLRT.FirstOrder
