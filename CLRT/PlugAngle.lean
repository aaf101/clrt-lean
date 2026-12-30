module

public import CLRT.PlugAngleShift
public import CLRT.PlugScatterBart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power gain of the angular exchange in `sec:plugangle`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CLRT.Plug
open Real Conditional Oracle Estimated

variable {n N : ℕ} {a b d r : ℝ} {F : ℝ → ℝ → ℝ}

private def pair (n : ℕ) (v : Fin (n+1) → ℝ) :=
  (v 0, colSq (fun i => v ((0:Fin (n+1)).succAbove i)))

private theorem pair_law (n : ℕ) :
    MeasurePreserving (pair n) (gaussian 0) ((gaussianReal 0 1).prod (chiSqLaw n)) := by
  have h : MeasurePreserving (Favor.splitColumn n)
      (gaussian 0) ((gaussianReal 0 1).prod (gaussian 0)) :=
    (Favor.splitColumn_pres n).symm _
  have hc : Measurable (colSq (ι := Fin n)) := by unfold colSq; fun_prop
  have hp : MeasurePreserving (Prod.map (id : ℝ → ℝ) (colSq (ι := Fin n)))
      ((gaussianReal 0 1).prod (gaussian 0)) ((gaussianReal 0 1).prod (chiSqLaw n)) := by
    refine ⟨measurable_id.prodMap hc,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hc,Measure.map_id]
    rfl
  exact hp.comp h


private theorem shifted_sq (c : ℝ) (v : Fin (n+1) → ℝ) :
    colSq (Pi.single 0 c + v) = (c + v 0)^2 + (pair n v).2 := by
  unfold colSq
  rw [Fin.sum_univ_succAbove _ 0]
  simp [pair,colSq]

private theorem pair_response (n : ℕ) (r a Q : ℝ) (hb : b ≠ 0) (F : ℝ → ℝ → ℝ)
    (v : Fin (n+1) → ℝ) :
    angularDiff (n+1) r a b F (Q,pair n v) =
      response n r b F (Pi.single 0 (a*√Q/b) + v) := by
  have h : 0 ≤ (pair n v).2 := by
    simp only [pair,colSq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (a*√Q + b*(pair n v).1)^2 = b^2 * (a*√Q/b + v 0)^2 := by
    rw [← mul_pow]
    congr 1
    change a*√Q + b*v 0 = _
    field_simp
  have h₁ : (a*√Q + b*(pair n v).1)^2 + (b*√(pair n v).2)^2 =
      b^2 * colSq (Pi.single 0 (a*√Q/b) + v) := by
    rw [he,shifted_sq,mul_pow b (√(pair n v).2),sq_sqrt h,mul_add]
  change centered (n+1) r F _ _ = _
  unfold response
  rw [h₁, he,mul_div_mul_left _ _ (pow_ne_zero 2 hb),Pi.add_apply,Pi.single_eq_same]


private theorem pair_gain (hN : 2 ≤ n+1) (hr : 0 < r) (hr' : 16*r < 1/((n+1:ℕ):ℝ))
    {Q : ℝ} (hQ : 0 < Q) (a : ℝ) (hb : b ≠ 0) (hm : Measurable (Function.uncurry F))
    (hf : ∀ d > 0, StrictMonoOn (F d) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) (F d) ∧
      ContinuousOn (F d) (Icc 0 1))
    (hi : Integrable (fun p => angularDiff (n+1) r a b F (Q,p))
      ((gaussianReal 0 1).prod (chiSqLaw n))) :
    (a = 0 → (∫ p, angularDiff (n+1) r a b F (Q,p)
        ∂(gaussianReal 0 1).prod (chiSqLaw n)) = 0) ∧
    (a ≠ 0 → 0 < ∫ p, angularDiff (n+1) r a b F (Q,p)
        ∂(gaussianReal 0 1).prod (chiSqLaw n)) := by
  let m : Fin (n+1) → ℝ := Pi.single 0 (a*√Q/b)
  have hp : MeasurePreserving (fun v => m + v) (gaussian 0) (gaussian m) :=
    ⟨measurable_const.add measurable_id,shifted_gaussian m⟩
  have hm' := response_measurable n r b hm
  have hs : Integrable (response n r b F) (gaussian m) := by
    apply (hp.integrable_comp hm'.aestronglyMeasurable).mp
    have ht := ((pair_law n).integrable_comp hi.aestronglyMeasurable).mpr hi
    exact ht.congr (ae_of_all _ (pair_response n r a Q hb F))
  have h := response_gain hN hr hr' hb hm hf hs
  have he : (∫ p, angularDiff (n+1) r a b F (Q,p) ∂(gaussianReal 0 1).prod (chiSqLaw n)) =
      ∫ v, response n r b F v ∂gaussian m := by
    rw [← (pair_law n).map_eq] at hi ⊢
    rw [integral_map (pair_law n).measurable.aemeasurable hi.aestronglyMeasurable,
      ← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable hm'.stronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ (pair_response n r a Q hb F))
  rw [he]
  exact ⟨fun h₀ => h.1 (by simp [h₀]),fun h₁ => h.2 (by positivity)⟩


private theorem axis_gain (hN : 2 ≤ N) (hr : 0 < r) (hr' : 16*r < 1/(N:ℝ))
    (a : ℝ) (hf : ∀ d > 0, StrictMonoOn (F d) (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) (F d) ∧ ContinuousOn (F d) (Icc 0 1))
    (hzero : ∀ x ∈ Icc (0:ℝ) 1, F 0 x = F 0 0)
    {q : Mat} (hq : q ∈ positive) :
    (a = 0 → angularDiff N r a 0 F q = 0) ∧ (a ≠ 0 → 0 < angularDiff N r a 0 F q) := by
  let := refLaw_atomless hN
  have hr1 := angle_small hN hr'
  change (a = 0 → centered N r F _ _ = 0) ∧ (a ≠ 0 → 0 < centered N r F _ _)
  simp only [zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  constructor
  · intro ha
    rw [ha,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact centered_zero N ⟨hr.le,by linarith only [hr,hr1]⟩ hzero
  · intro ha
    have hp : 0 < (a*√q.1)^2 := sq_pos_of_ne_zero
      (mul_ne_zero ha (sqrt_pos_of_pos hq.1).ne')
    have hs : ∀ᵐ s ∂refLaw N, s ∈ Ico (0:ℝ) 1 := by
      have ht : ∀ᵐ s ∂refLaw N, s ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [refLaw_support N,ht] with s hs ht
      exact ⟨hs.1,hs.2.lt_of_ne ht⟩
    rw [div_self hp.ne',centered,angularAverage_at_one _ hr.le]
    exact sub_pos.mpr (angular_axis_gain (hf _ hp).1 (hf _ hp).2.1
      (hf _ hp).2.2 hs hr.le hr1)


/-- Appendix `sec:plugangle`, equation `eq:flagcov`. The accepted minus rejected
response integrates to zero at the null and is strictly positive at every
identified alternative, including the axis where the second mean vanishes. -/
theorem angle_gain (hN : 2 ≤ N) (hr : 0 < r) (hr' : 16*r < 1/(N:ℝ))
    (a b : ℝ) (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hf : ∀ d > 0, StrictMonoOn (F d) (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) (F d) ∧
      ContinuousOn (F d) (Icc 0 1))
    (hzero : ∀ x ∈ Icc (0:ℝ) 1, F 0 x = F 0 0)
    (hi : Integrable (angularDiff N r a b F) (bartLaw N)) :
    (a = 0 → (∫ q, angularDiff N r a b F q ∂bartLaw N) = 0) ∧
    (a ≠ 0 → 0 < ∫ q, angularDiff N r a b F q ∂bartLaw N) := by
  by_cases hb : b = 0
  · subst b
    exact angle_integrate hi ((bart_positive hN).mono fun _ h =>
      axis_gain hN hr hr' a hf hzero h)
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  rw [bartLaw,Nat.add_sub_cancel] at hi ⊢
  rw [integral_prod _ hi]
  apply angle_integrate hi.integral_prod_left
  filter_upwards [angle_chi_pos n,hi.prod_right_ae] with q hq hqi
  exact pair_gain hN hr hr' hq a hb hm hf hqi

end CLRT.Plug

