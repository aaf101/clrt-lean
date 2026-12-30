module

public import CLRT.ChartFrequency
public import CLRT.ChartCap
public import CLRT.DirectionUpperEnergy
public import CLRT.FisherWeighted
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian chart estimates for `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace CLRT.Chart
open DirectionUpper Rates Upper FirstOrder
variable {k n : ℕ}

variable {α B a : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
variable {X : Coordinates} {ψ : Test (Columns (n+2))}

private theorem weight_floor {v u : Fin k → ℝ} (hv : colSq v = 1) (hu : colSq u = 1)
    (hB : 1 ≤ B) : 1/4 ≤ weight v B u := by
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  have hr := rad_pos v h₀ u
  have hs : rad v B u ≤ 3 := by
    have hg : gap v u ≤ 2 := by
      unfold gap
      linarith [(abs_le.mp (dot_bound hv hu)).1]
    rw [rad,chord_sq hv hu]
    have hq : Real.sqrt (2 * gap v u) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith [(div_le_one h₀).mpr hB]
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < rad v B u / 4)
  rw [DirectionUpper.weight, ← inv_div (rad v B u) 4,Real.log_inv]
  linarith

private theorem mapped_weight (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1))
    (hB : 1 ≤ B) {x : Vec n} (hx : x ∈ closedBall 0 (B/2)) :
    Real.log B ≤ weight (mapped H B 0) B (mapped H B x) + 4*‖x‖ := by
  let v := mapped H B 0
  let u := mapped H B x
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  have h₁ : Real.log B ≤ weight v B v := weight_cap (mapped_unit H B 0) (mapped_unit H B 0)
    h₀ (by
      have hh : colDot v v = 1 := by simpa [v,colDot,colSq,sq] using mapped_unit H B 0
      change 1-colDot v v ≤ 1/B^2
      rw [hh,sub_self]
      positivity)
  have hh := (mapped_bounds H h₀ hx (mem_closedBall_self (by positivity))).2
  rw [dist_zero_right] at hh
  have ht : Real.sqrt (colSq (u-v)) * B ≤ 2*‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ colSq (u-v) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    unfold u v
    nlinarith [sq_nonneg ‖x‖]
  have hg := (weight_change v h₀ u v).trans (mul_le_mul_of_nonneg_left
    (add_le_add (slope_range v h₀ u).2 (slope_range v h₀ v).2) (Real.sqrt_nonneg _))
  unfold u v at *
  linarith only [h₁,(abs_le.mp hg).1,ht]


theorem window_weight (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1)) (hB : 1 ≤ B)
    {x : Vec n} (hx : x ∈ closedBall 0 (B/2)) :
    Real.exp (-‖x‖^2) * (Real.log B)^2 ≤ 514 * (weight (mapped H B 0) B (mapped H B x))^2 := by
  let w := weight (mapped H B 0) B (mapped H B x)
  have hw : 1/4 ≤ w := weight_floor (mapped_unit _ _ _) (mapped_unit _ _ _) hB
  have hm : Real.log B ≤ w + 4*‖x‖ := mapped_weight H hB hx
  have ht : (Real.log B)^2 ≤ 2*w^2 + 32*‖x‖^2 := by
    nlinarith [pow_le_pow_left₀ (Real.log_nonneg hB) hm 2, sq_nonneg (w-4*‖x‖)]
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  change _ ≤ _ * (514*w^2)
  have h₁ : 32 ≤ 512*w^2 := by nlinarith
  have hh := Real.add_one_le_exp (‖x‖^2)
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hh (sq_nonneg w),mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg w),
    sq_nonneg w]

theorem paired_nonneg (h : feasible X n hα ψ) (a B : ℝ) (u : Fin (n+2) → ℝ)
    (hu : colSq u = 1) : pairGain ψ (clrtLevel n hα).1 a B u ∈ Icc (0:ℝ) 1 := by
  let φ := (clrtLevel n hα).1
  unfold pairGain
  exact ⟨by linarith only [feasible_nonneg h a B u hu,feasible_nonneg h (-a) B u hu],
    by linarith only [(gain_mem (columnsLaw (a • u) (B • u)) ψ φ).2,
      (gain_mem (columnsLaw ((-a) • u) (B • u)) ψ φ).2]⟩

theorem window_eq (h : feasible X n hα ψ) (H : Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2))
    (a B : ℝ) (x : Vec (n+1)) :
    ‖window (Chart.gain H ψ (clrtLevel n hα).1 a B) x‖ =
      pairGain ψ (clrtLevel n hα).1 a B (mapped H B x) * Real.exp (-‖x‖^2) := by
  rw [window,gain_real,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (paired_nonneg h _ _ _ (realChart_unit _ _ _)).1,
    Complex.norm_exp,← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.ofReal_re]
  rfl


private theorem weighted_int (ψ φ : Test (Columns k)) (a B : ℝ)
    (f : (Fin k → ℝ) → ℝ) (hf : Measurable f) (M : ℝ) (hm : ∀ u, colSq u = 1 → f u ∈ Icc 0 M)
    (j : Fin k) :
    Integrable (fun u => (f u)^2 * Rates.gain (columnsLaw (a • u) (B • u)) ψ φ)
      (directions k) := by
  refine (gain_int ψ φ a B).bdd_mul (c:=M^2) (hf.pow_const 2).aestronglyMeasurable
    ((directions_unit j).mono fun u hu => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hm u hu).1 (hm u hu).2 _

theorem weighted_pair (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ X ψ, feasible X n hα ψ → ∀ a B : ℝ, a^2 ≤ B^2 → 0 < B →
    ∀ f L : (Fin (n+2) → ℝ) → ℝ, Measurable f → Measurable L →
      (∃ M : ℝ, ∀ u, colSq u = 1 → f u ∈ Icc 0 M ∧ L u ∈ Icc 0 M) →
      (∀ u v, colSq u = 1 → colSq v = 1 →
        |f u - f v| ≤ Real.sqrt (colSq (u-v)) * (L u + L v)) →
      Integrable (fun u => (f u)^2 * pairGain ψ (clrtLevel n hα).1 a B u)
        (directions (n+2)) ∧
      B^4 * (∫ u, (f u)^2 * pairGain ψ (clrtLevel n hα).1 a B u ∂directions (n+2)) ≤
      K * ((∫ u, (f u)^2 ∂directions (n+2)) + (∫ u, (L u)^2 ∂directions (n+2))) := by
  obtain ⟨K,hK,h⟩ := Fisher.weighted_bound n hα
  refine ⟨K,hK,?_⟩
  intro X ψ hψ a B ha hB f L hf hL hm hl
  have h₁ := h X ψ hψ a B ha hB.ne' f L hf hL hm hl
  have h₂ := h X ψ hψ (-a) B (by rwa [neg_sq]) hB.ne' f L hf hL hm hl
  obtain ⟨M,hM⟩ := hm
  have hi := weighted_int ψ (clrtLevel n hα).1 a B f hf M (fun u hu => (hM _ hu).1) 0
  have hj := weighted_int ψ (clrtLevel n hα).1 (-a) B f hf M (fun u hu => (hM _ hu).1) 0
  simp_rw [pairGain, ← mul_div_assoc,mul_add]
  refine ⟨(hi.add hj).div_const _,?_⟩
  rw [integral_div,integral_add hi hj]
  linarith only [h₁,h₂]

theorem window_cont (ψ φ : Test (Columns (n+1))) (H : Vec (n+1) ≃ₗᵢ[ℝ] Vec (n+1))
    (a B : ℝ) : Continuous (window (Chart.gain H ψ φ a B)) := by
  have hc : Continuous (fun x : Vec n => Chart.gain H ψ φ a B (fun i => (x i:ℂ))) := by
    simp_rw [gain_real]
    exact Complex.continuous_ofReal.comp ((paired_cont ψ φ a B).comp (mapped_cont H B))
  exact hc.mul (by fun_prop)


private theorem tail_gauss (hB : 0 < B) {t : ℝ} (ht : B/2 ≤ t) :
    Real.exp (-t^2) ≤ (256/B^4)*Real.exp (-(1/2)*t^2) := by
  have hh : B^2 ≤ 16*Real.exp (t^2/4) := by nlinarith [Real.add_one_le_exp (t^2/4)]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) hh 2
  rw [show -t^2 = -(t^2/4+t^2/4) + -(1/2)*t^2 by ring,Real.exp_add,
    Real.exp_neg,Real.exp_add,← sq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  field_simp
  linarith

def tailMass (n : ℕ) := 256 * ∫ x : Vec n, Real.exp (-(1/2) * ‖x‖^2)
theorem tailMass_nonneg (n : ℕ) : 0 ≤ tailMass n :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem window_integral (h : feasible X n hα ψ) (H : Vec (n+2) ≃ₗᵢ[ℝ] Vec (n+2))
    (a : ℝ) (hB : 0 < B) :
    let W := window (Chart.gain H ψ (clrtLevel n hα).1 a B)
    (∫ x, ‖W x‖) ≤ (∫ x in closedBall 0 (B/2), ‖W x‖) + tailMass (n+1)/B^4 := by
  intro W
  have hm := (window_cont ψ (clrtLevel n hα).1 H a B).norm.aestronglyMeasurable (μ:=volume)
  have hW : Integrable (fun x => ‖W x‖) := by
    refine (gauss_integrable (n+1) zero_lt_one).mono' hm ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _),window_eq h,neg_one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (paired_nonneg h _ _ _ (mapped_unit _ _ _)).2
  conv_lhs => rw [← integral_add_compl measurableSet_closedBall hW
    (s:=closedBall (0:Vec (n+1)) (B/2))]
  apply add_le_add le_rfl
  have hi := (gauss_integrable (n+1) (by norm_num : (0:ℝ) < 1/2)).const_mul (256/B^4)
  refine (integral_mono_ae hW.integrableOn hi.integrableOn ?_).trans
    ((setIntegral_le_integral hi (ae_of_all _ fun x => by positivity)).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    have ht : B/2 ≤ ‖x‖ := by exact le_of_not_ge (by simpa using hx)
    rw [window_eq h]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (paired_nonneg h _ _ _
      (mapped_unit _ _ _)).2).trans (tail_gauss hB ht)
  · rw [integral_const_mul,tailMass]
    ring

end CLRT.Chart
