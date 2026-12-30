module
public import CLRT.PosteriorReplaceTaylor
import all CLRT.FisherWeightedCosh
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing long chords in the weighted posterior comparison, Appendix G. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Posterior
open Energy
open Conditional (gaussian)
variable {k : ℕ} {n e u T : Fin k → ℝ} {b t δ : ℝ}
  {A : ℝ≥0} {f : (Fin k → ℝ) → ℝ}

variable {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {S : Fin k → ℝ} {a M : ℝ}

def H (μ : Measure (Fin k → ℝ)) (a : ℝ) (S : Fin k → ℝ) :=
   ∫ u, cosh (a * colDot u S) ∂μ

theorem cosh_int (hu : ∀ᵐ u ∂μ, colSq u = 1) (a : ℝ) (S : Fin k → ℝ) :
    Integrable (fun u => cosh (a * colDot u S)) μ := by
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold colDot; fun_prop)
    (exp (|a| * strength S))
  filter_upwards [hu] with u h
  rw [norm_of_nonneg (cosh_pos _).le]
  apply (cosh_le _).trans
  rw [exp_le_exp,abs_mul]
  exact mul_le_mul_of_nonneg_left ((cs u S).trans_eq (by rw [unit_strength h,one_mul]))
    (abs_nonneg _)

private theorem integrated_remainder (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (hδ : 0 ≤ δ) (hc : ∀ᵐ u ∂μ, strength (u-n) ≤ δ) (ha : 0 ≤ a)
    (hr : |colDot n S| ≤ M) :
    |H μ a S - cosh (a*colDot n S) -
      sinh (a*colDot n S) * (a*(colDot (meanDir μ) S - colDot n S))| ≤
      (a^2 * (M^2 + strength (tangential n S)^2) *
        exp (a*(M+δ*strength (tangential n S)))) * second μ n := by
  let K := a*(M+δ*strength (tangential n S))
  let R (u : Fin k → ℝ) := cosh (a*colDot u S) - cosh (a*colDot n S) -
      sinh (a*colDot n S) * (a*(colDot u S - colDot n S))
  have hi : Integrable (fun u => colDot u S) μ := by
    exact (unit_dot_int hu S).congr (ae_of_all _ fun _ => dot_flip _ _)
  have he : (∫ u, R u ∂μ) = H μ a S - cosh (a*colDot n S) -
      sinh (a*colDot n S) * (a*(colDot (meanDir μ) S - colDot n S)) := by
    have h₁ : Integrable (fun u => cosh (a*colDot u S) - cosh (a*colDot n S)) μ := (cosh_int hu a S).sub (integrable_const (cosh (a*colDot n S)))
    have h₂ : Integrable (fun u => sinh (a*colDot n S) * (a*(colDot u S - colDot n S))) μ := ((hi.sub (integrable_const (colDot n S))).const_mul a).const_mul (sinh (a*colDot n S))
    unfold R H
    rw [integral_sub h₁ h₂,integral_sub (cosh_int hu a S) (integrable_const _),
      integral_const_mul,integral_const_mul,integral_sub hi (integrable_const _),
      integral_const,integral_const,probReal_univ,one_smul,one_smul,dot_flip (meanDir μ),
      dot_mean hu S]
    simp only [dot_flip S]
  rw [← he,← Real.norm_eq_abs,second,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((chord_int hn hu).const_mul _)
  filter_upwards [hu,hc] with u h hi
  have hy : |a * colDot n S| ≤ K := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      (hr.trans (le_add_of_nonneg_right (mul_nonneg hδ (sqrt_nonneg _)))) ha
  have hx : |a * colDot u S| ≤ K := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (dot_cap hn h hr hi) ha
  have hh := cosh_remainder hx hy
  rw [← mul_sub] at hh
  rw [norm_of_nonneg hh.1]
  apply hh.2.trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (dot_error_sq hn hr u) (sq_nonneg a)) (exp_pos K).le).trans_eq (by unfold K; ring)

private theorem coefficient {L D V : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    M*(V/2*M+D*L) + (M^2+L^2)*V ≤
      (2*M^2)*(1+L^2)*(D+V) := by
  have hm : 1 ≤ M^2 := by nlinarith
  have h₁ : M*L ≤ 2*M^2*(1+L^2) := by
    linarith only [sq_nonneg (M-L),sq_nonneg M,sq_nonneg L,
      mul_le_mul_of_nonneg_right hm (sq_nonneg L)]
  have h₂ : M^2/2 + (M^2+L^2) ≤ 2*M^2*(1+L^2) := by
    linarith only [sq_nonneg M,sq_nonneg L,mul_le_mul_of_nonneg_right hm (sq_nonneg L)]
  linarith only [mul_le_mul_of_nonneg_right h₁ hD,mul_le_mul_of_nonneg_right h₂ hV]

/-- The Taylor estimate in Appendix G for a posterior supported on
the δ-cap about n. Here l is the length of the tangential part of S. -/
theorem posterior_taylor (hn : colSq n = 1) (hu : ∀ᵐ u ∂μ, colSq u = 1)
    (hδ : 0 ≤ δ) (hc : ∀ᵐ u ∂μ, strength (u-n) ≤ δ)
    (ha : 0 ≤ a) (hM : 1 ≤ M) (hr : |colDot n S| ≤ M) :
    let l := strength (tangential n S)
    |H μ a S - cosh (a * |colDot n S|)| ≤
      a^2 * (2*M^2) * (1+l^2) * exp (a*(M+δ*l)) * (tang μ n+second μ n) := by
  let l := strength (tangential n S)
  let y := a * colDot n S
  let K := a*(M+δ*l)
  let X := sinh y * (a*(colDot (meanDir μ) S - colDot n S))
  have hl : 0 ≤ l := sqrt_nonneg _
  have hy : |y| ≤ a*M := by
    rw [show y = _ from rfl,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hr ha
  have he : |sinh y| ≤ a*M * exp K := by
    apply (sinh_le y).trans
    exact mul_le_mul hy (exp_le_exp.mpr (hy.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hδ hl)) ha))) (exp_pos _).le
      (mul_nonneg ha (zero_le_one.trans hM))
  have hx : |X| ≤ (a*M * exp K) * (a*(second μ n/2*M + tang μ n*l)) := by
    unfold X
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul he (mul_le_mul_of_nonneg_left (mean_displacement hn hu hr) ha)
      (mul_nonneg ha (abs_nonneg _)) (mul_nonneg (mul_nonneg ha (zero_le_one.trans hM)) (exp_pos _).le)
  dsimp only
  rw [show cosh (a * |colDot n S|) = cosh y by
    rw [← cosh_abs y,show y = _ from rfl,abs_mul,abs_of_nonneg ha]]
  have hq := abs_sub_le (H μ a S - cosh y) X 0
  simp only [sub_zero] at hq
  apply hq.trans
  have ht := integrated_remainder hn hu hδ hc ha hr
  have hq := mul_le_mul_of_nonneg_left (coefficient (L:=l) hM
    (show 0 ≤ tang μ n from sqrt_nonneg _) (second_nonneg μ n))
    (show 0 ≤ a^2 * exp K by positivity)
  apply (add_le_add ht hx).trans
  unfold K l at *
  linarith only [hq]

theorem clipped_taylor (j : Fin k) (hn : colSq n = 1) (hl : Lip f A) (hm : Measurable f)
    (hp : 0 < mass b n f) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hM : 1 ≤ M)
    (hr : |colDot n S| ≤ M) :
    let ν := (law b n f).map (clip δ n)
    let l := Real.sqrt (colSq S - (colDot n S)^2)
    |H ν a S - cosh (a * |colDot n S|)| ≤
      a^2 * (2*M^2) * (1+l^2) * exp (a*(M+δ*l)) * (tang ν n+second ν n) := by
  let _ := law_prob j hn hl hm hp
  have hh := posterior_taylor hn (clipped_unit hn (law_unit j b n f) δ) hδ
    (clipped_close _ _ hδ) ha hM hr
  simpa only [strength,tangential_sq hn] using hh

end CLRT.Fisher.Posterior

