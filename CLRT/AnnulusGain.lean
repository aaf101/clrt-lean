module
public import CLRT.AnnulusWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Positivity of both integrated differences in Appendix F. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Rates
variable {C : Coordinates} {hα : α ∈ Ioo (0:ℝ) 1}
    {ψ : Test (Columns (n+2))} {f : ℝ → ℝ}

def delta (ψ φ : Test (Columns k)) (p : Columns k) := ψ.reject p - φ.reject p

theorem delta_le (ψ φ : Test (Columns k)) (p : Columns k) : |delta ψ φ p| ≤ 1 := by
  rw [abs_le,delta]
  constructor <;> linarith [(ψ.bounds p).1,(ψ.bounds p).2,(φ.bounds p).1,(φ.bounds p).2]

private theorem signed_tilt (ψ φ : Test (Columns k)) {u : Fin k → ℝ} (hu : colSq u = 1)
    (v : Fin k → ℝ) (a : ℝ) :
    Integrable (fun p => delta ψ φ p * exp (a * Oracle.X u p - a^2/2)) (columnsLaw 0 v) ∧
    (∫ p, delta ψ φ p * exp (a * Oracle.X u p - a^2/2) ∂columnsLaw 0 v) =
      gain (columnsLaw (a • u) v) ψ φ := by
  have hi := Oracle.integrable_lr u v a
  simp only [gain,Oracle.projected_tilt u hu v,delta,sub_mul]
  rw [integral_sub (ψ.mul_integrable hi) (φ.mul_integrable hi)]
  exact ⟨(ψ.mul_integrable hi).sub (φ.mul_integrable hi),rfl⟩

private theorem tilt_gain (hψ : feasible C n hα ψ) (hf : RadialWeight f)
    (a : ℝ) (v : Fin (n+2) → ℝ) :
    0 ≤ ∫ p, delta ψ (clrtLevel n hα).1 p * tilted a f (p.1,v) ∂columnsLaw 0 v := by
  let φ := (clrtLevel n hα).1
  by_cases h : v = 0
  · subst v
    simp only [tilted,direction,smul_zero,colDot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      integral_mul_const,delta,integral_sub (ψ.integrable _) ((clrtLevel n hα).1.integrable _)]
    change 0 ≤ gain (columnsLaw 0 0) ψ (clrtLevel n hα).1 * _
    rw [feasible_null hψ,zero_mul]
  have hu := direction_unit h
  have he : strength v • direction v = v :=
    smul_inv_smul₀ (mt (strength_zero_iff v).mp h) v
  have hg (t : ℝ) := feasible_nonneg hψ t (strength v) (direction v) hu
  simp only [he] at hg
  obtain ⟨hi,hi'⟩ := signed_tilt ψ φ hu v a
  obtain ⟨hj,hj'⟩ := signed_tilt ψ φ hu v (-a)
  have eq (p : Columns (n+2)) :
      delta ψ φ p * tilted a f (p.1,v) =
      f (strength v)/2 * (delta ψ φ p * exp (a*Oracle.X (direction v) p-a^2/2) +
        delta ψ φ p * exp (-a*Oracle.X (direction v) p-(-a)^2/2)) := by
    simp only [tilted,Scalar.ratio,cosh_eq,Oracle.X,exp_sub,neg_mul,neg_sq,neg_div,exp_neg]
    ring
  change 0 ≤ ∫ p, delta ψ φ p * tilted a f (p.1,v) ∂columnsLaw 0 v
  simp_rw [eq]
  rw [integral_const_mul,integral_add hi hj,hi',hj']
  exact mul_nonneg (div_nonneg (hf.nonneg _ (sqrt_nonneg _)) (by norm_num)) (add_nonneg (hg _) (hg _))

private theorem quadratic_gain (hψ : feasible C n hα ψ) (hf : RadialWeight f)
    (v : Fin (n+2) → ℝ) :
    0 ≤ ∫ p, delta ψ (clrtLevel n hα).1 p * quadratic f (p.1,v) ∂columnsLaw 0 v := by
  have h := (ABC.edgeGain_mem hψ v).1
  unfold ABC.edgeGain at h
  simp only [quadratic,mul_left_comm (delta _ _ _) (f _),integral_const_mul]
  unfold delta
  apply mul_nonneg (hf.nonneg (strength v) (sqrt_nonneg _))
  exact nonneg_of_mul_nonneg_right h (by norm_num)

def NonnegativeGain (ψ φ : Test (Columns k)) (K : Columns k → ℝ) :=
  Integrable (fun p => delta ψ φ p * K p) (reference k) ∧
  0 ≤ ∫ p, delta ψ φ p * K p ∂reference k

private theorem mix_gain {ψ φ : Test (Columns k)} {K : Columns k → ℝ}
    (hi : Integrable K (reference k) ∧ ∀ v, Integrable (fun S => K (S,v)) (gaussian 0))
    (hg : ∀ v, 0 ≤ ∫ p, delta ψ φ p * K (p.1,v) ∂columnsLaw 0 v) :
    NonnegativeGain ψ φ (average K) := by
  have hm : Measurable (delta ψ φ) := ψ.measurable.sub φ.measurable
  obtain ⟨hit,he⟩ := mix_identity hi.1 hm (delta_le ψ φ) hi.2
  exact ⟨hit,(integral_nonneg hg).trans_eq he.symm⟩

/-- Appendix F, `sec:rapid`. For every randomized weak improvement, the
two integrals of h against L and Q are finite and nonnegative. -/
theorem weighted_comparisons (hψ : feasible C n hα ψ) {l : ℝ → ℝ}
    (hf : RadialWeight f) (hl : RadialWeight l) (a : ℝ) :
    NonnegativeGain ψ (clrtLevel n hα).1 (average (tilted a f)) ∧
    NonnegativeGain ψ (clrtLevel n hα).1 (average (quadratic l)) :=
  ⟨mix_gain (tilted_int _ _ hf) (tilt_gain hψ hf a),
    mix_gain (quadratic_int _ hl) (quadratic_gain hψ hl)⟩

end CLRT.Annulus
