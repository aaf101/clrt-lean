module

public import CLRT.DirectionUpperCosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharpened strip bound for the paired gain in `eq:complex`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.DirectionUpper
open Rates Upper FirstOrder

variable {k : ℕ} {v w : Fin k → ℝ}

def pairGain (ψ φ : Test (Columns k)) (a b : ℝ) (u : Fin k → ℝ) :=
  (gain (columnsLaw (a • u) (b • u)) ψ φ +
    gain (columnsLaw ((-a) • u) (b • u)) ψ φ) / 2

private theorem smaller {R b a y : ℝ} (hr : 2 ≤ R) (he : a^2+b^2 = R^2) (ha : a^2 ≤ b^2) :
    1 ≤ |b * Real.cosh y| ∧ R^2 ≤ 2 * (b * Real.cosh y)^2 ∧ R ≤ 2 * |b * Real.cosh y| := by
  have hb : |b| ≤ |b * Real.cosh y| := by
    rw [abs_mul,abs_of_pos (Real.cosh_pos _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh y)
  have hd := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,sq_abs] at hd
  have hh : R^2 ≤ 2 * (b * Real.cosh y)^2 := by linarith
  have hs : R ≤ 2 * |b * Real.cosh y| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    nlinarith
  exact ⟨by linarith,hh,hs⟩


private theorem simplify_strip {K J A R H b y : ℝ} (hK : 0 < K) (hJ : 0 < J) (hA : 0 < A)
    (hr : 2 ≤ R) (hH : H ≤ 1/2) (hu : 1 ≤ R*H) (hy : |y| ≤ H)
    (hb : 1 ≤ |b|) (hc : R^2 ≤ 2*b^2) (hd : R ≤ 2*|b|) :
    Real.exp (R^2 * Real.sinh y ^ 2 / 2) *
      (3 * (K/b^2) + 2 * A * |Real.sinh y| * (J/|b|)) ≤
      (6*K+8*A*J) * Real.exp (3*(R*H)^2) / R^2 := by
  have hp : 0 < R := by linarith
  have hf := zero_lt_one.trans_le hb
  have hg := abs_pos.mp hf
  have hH' := (abs_nonneg y).trans hy
  have hy' := (small_sinh (hy.trans hH)).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have he : Real.exp (R^2 * Real.sinh y ^ 2 / 2) ≤ Real.exp (2*(R*H)^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hy' 2
    rw [sq_abs] at h
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg R)]
  have h₁ : K / b^2 ≤ 2*K / R^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc hK.le]
  have h₂ : J / |b| ≤ 2*J / R := by
    rw [div_le_div_iff₀ hf hp]
    linarith only [mul_le_mul_of_nonneg_left hd hJ.le]
  refine (mul_le_mul he (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 2*A)) h₂
      (by positivity) (by positivity))) (by positivity) (by positivity)).trans ?_
  have hl : R*H ≤ Real.exp ((R*H)^2) := by
    nlinarith [Real.add_one_le_exp ((R*H)^2)]
  rw [show 3*(R*H)^2 = 2*(R*H)^2 + (R*H)^2 by ring,Real.exp_add,
    mul_left_comm _ (Real.exp _),mul_div_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  field_simp
  rw [mul_pow] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*A*J by positivity),
    mul_le_mul_of_nonneg_left (hu.trans hl) hK.le]


/-- `eq:complex`. On a complex strip of half-width H the paired gain
is of inverse quadratic order after absorbing the Gaussian growth. -/
theorem pair_strip (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ C ψ, feasible C n hα ψ → ∀ R a b H : ℝ,
      2 ≤ R → a^2+b^2 = R^2 → a^2 ≤ b^2 → H ≤ 1/2 → 1 ≤ R*H →
      CircleControl (pairGain ψ (clrtLevel n hα).1 a b) H
        (A * Real.exp (3*(R*H)^2)/R^2) := by
  obtain ⟨K,hK,hf⟩ := weighted_deficit n hα
  obtain ⟨J,hJ,hg⟩ := weighted_perp n hα
  let c := zStar hα
  let A := Real.exp ((1+|c|)^2/2)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨6*K+8*A*J,by positivity,?_⟩
  intro C ψ hψ R a b H hr he ha hH hu v w hv hw ho
  let φ := (clrtLevel n hα).1
  refine ⟨fun z => (analyticGain ψ φ a b v w z + analyticGain ψ φ (-a) b v w z)/2,
    ((analyticGain_entire ψ φ v w a b).add (analyticGain_entire ψ φ v w (-a) b)).div_const _,
    fun x => ?_,fun z hz => ?_⟩
  · dsimp only [pairGain]
    rw [analyticGain_real,analyticGain_real]
    push_cast
    rfl
  · let V := path v w z.re
    let W := perp v w z.re
    let t := b * Real.cosh z.im
    let s := |a * Real.cosh z.im|
    let E := Real.exp ((a^2+b^2)*Real.sinh z.im^2/2)
    let D := 2 * A * |Real.sinh z.im|
    have hV := path_unit hv hw ho z.re
    obtain ⟨hb,hc,hd⟩ := smaller (y := z.im) hr he ha
    have hi : Integrable (cost ψ φ V c s) (columnsLaw 0 (t • V)) ∧
        (∫ p, cost ψ φ V c s p ∂columnsLaw 0 (t • V)) ≤ K / t^2 :=
      hf C ψ hψ t V hV hb s (abs_nonneg _)
    have hj : Integrable (perpCost ψ φ V) (columnsLaw 0 (t • V)) ∧
        (∫ p, perpCost ψ φ V p ∂columnsLaw 0 (t • V)) ≤ J / |t| :=
      hg C ψ hψ t V hV hb
    have hm : Integrable (fun p => E * (3 * cost ψ φ V c s p + D * perpCost ψ φ V p))
        (columnsLaw 0 (t • V)) :=
      ((hi.1.const_mul 3).add (hj.1.const_mul D)).const_mul E
    dsimp only
    rw [paired_gain (φ := φ) (feasible_similar hψ) (known_clrt_condSimilar n hα) hv hw ho a b c]
    refine (norm_integral_le_of_norm_le hm
      (ae_of_all _ (centered_bound ψ φ hv hw ho a b z.re z.im c))).trans ?_
    rw [integral_const_mul,integral_add (hi.1.const_mul _) (hj.1.const_mul _),
      integral_const_mul,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0:ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left hj.2 (by unfold D; positivity : 0 ≤ D)))
      (Real.exp_pos _).le).trans ?_
    rw [he]
    exact simplify_strip hK hJ hA hr hH hu hz hb hc hd

end CLRT.DirectionUpper
