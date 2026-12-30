module

public import CLRT.FisherWeightedMirror
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Fisher
open Real Oracle FirstOrder
variable {n k : ℕ} {α a b q y d C c t A δ : ℝ}
variable {X r e W Y h : ℝ}

open Conditional (gaussian)
namespace Window

private def raw (ψ φ : Test (Columns k)) (T u : Fin k → ℝ) (a : ℝ) (S : Fin k → ℝ) :=
  change ψ φ T S * cosh (a * colDot u S)

private theorem raw_exp_int (ψ φ : Test (Columns k)) (T u : Fin k → ℝ) (a : ℝ) :
    Integrable (fun S => change ψ φ T S * exp (a*colDot u S)) (gaussian 0) := by
  have hi : Integrable (fun S => exp (a * colDot u S)) (gaussian 0) := by
    simpa only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum] using
      integrable_exp_dot (a • u)
  exact hi.bdd_mul (c := 1) (change_meas ψ φ T).aestronglyMeasurable
    (ae_of_all _ fun S => by rw [norm_eq_abs]; exact change_abs ψ φ T S)

private theorem pair_raw (ψ φ : Test (Columns k)) (T u : Fin k → ℝ) (a : ℝ)
    (hu : colSq u = 1) :
    Integrable (raw ψ φ T u a) (gaussian 0) ∧
    pair ψ φ u a T = 2*exp (-(a^2)/2) * ∫ S, raw ψ φ T u a S ∂gaussian 0 := by
  have ht (a : ℝ) : sGain ψ φ u a T =
      exp (-(a^2)/2) * ∫ S, change ψ φ T S * exp (a*colDot u S) ∂gaussian 0 := by
    rw [sGain,column_tilt _ (change_meas ψ φ T),colSq_smul,hu,mul_one]
    simp only [colDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  have he (S : Fin k → ℝ) : raw ψ φ T u a S =
      (change ψ φ T S * exp (a*colDot u S) + change ψ φ T S * exp (-a*colDot u S))/2 := by
    rw [raw,cosh_eq,neg_mul]
    ring
  constructor
  · exact (((raw_exp_int ψ φ T u a).add (raw_exp_int ψ φ T u (-a))).div_const 2).congr
      (ae_of_all _ fun S => (he S).symm)
  · simp_rw [pair,ht,neg_sq,he]
    rw [integral_div,integral_add (raw_exp_int ψ φ T u a) (raw_exp_int ψ φ T u (-a))]
    ring


private theorem change_zero {ψ φ : Test (Columns k)} {T : Fin k → ℝ}
    (hs : conditionalRejection ψ T = conditionalRejection φ T) :
    (∫ S, change ψ φ T S ∂gaussian 0) = 0 := by
  have hi (ψ : Test (Columns k)) : Integrable (fun S => ψ.reject (S,T)) (gaussian 0) := by
    refine Integrable.of_bound
      (ψ.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun S => ?_)
    rw [norm_of_nonneg (ψ.bounds (S,T)).1]
    exact (ψ.bounds _).2
  unfold change
  rw [integral_sub (hi ψ) (hi φ)]
  exact sub_eq_zero.mpr hs


private theorem blend_id (x y X δ : ℝ) : x^2*cosh (X+δ) + y^2*cosh (X-δ) =
    (x^2+y^2)*blend (ratio x y) X δ := by
  rw [cosh_add,cosh_sub,blend,mul_add (x^2+y^2),← mul_assoc (x^2+y^2) (ratio x y*sinh X),← mul_assoc (x^2+y^2) (ratio x y),ratio_mul]
  ring

private theorem raw_balance (ψ φ : Test (Columns k)) (T u S : Fin k → ℝ) (a c x y : ℝ) :
    (x^2+y^2) * (change ψ φ T S * score a c (ratio x y) u T S) =
    x^2 * raw ψ φ T u a S + y^2 * raw ψ φ T (mirror T u) a S -
      change ψ φ T S * ((x^2+y^2)*cosh (a*colDot (lineUnit T) u*√c)) := by
  let v := lineUnit T
  have h₁ : a*colDot u S = a*colDot v u * colDot v S + a*cross v u S := by
    unfold cross;ring
  have h₂ : a*colDot (mirror T u) S = a*colDot v u * colDot v S - a*cross v u S := by
    rw [mirror_dot];unfold v;ring
  unfold raw score
  dsimp only
  rw [h₁,h₂]
  unfold v
  linarith only [congrArg (fun t => change ψ φ T S * t) (blend_id x y
    (a*colDot (lineUnit T) u * colDot (lineUnit T) S) (a*cross (lineUnit T) u S))]

/-- Conditional pairing of directions in `eq:fisher` after the sign average. -/
theorem balance (ψ φ : Test (Columns k)) (T u : Fin k → ℝ) (a c x y : ℝ)
    (hu : colSq u = 1) (hs : conditionalRejection ψ T = conditionalRejection φ T) :
    let g := fun S => (x^2+y^2) * (change ψ φ T S * score a c (ratio x y) u T S)
    Integrable g (gaussian 0) ∧
    x^2 * pair ψ φ u a T + y^2 * pair ψ φ (mirror T u) a T =
      2*exp (-(a^2)/2) * ∫ S, g S ∂gaussian 0 := by
  intro g
  have hv := ((mirror_preserves T).2 u).1.trans hu
  obtain ⟨hi,he⟩ := pair_raw ψ φ T u a hu
  obtain ⟨hj,hf⟩ := pair_raw ψ φ T (mirror T u) a hv
  let r := (x^2+y^2)*cosh (a*colDot (lineUnit T) u*√c)
  let w := fun S => x^2 * raw ψ φ T u a S + y^2 * raw ψ φ T (mirror T u) a S
  have hw : Integrable w (gaussian 0) := (hi.const_mul _).add (hj.const_mul _)
  have hg : g = fun S => w S - change ψ φ T S * r :=
    funext fun S => raw_balance ψ φ T u S a c x y
  rw [hg]
  refine ⟨hw.sub ((change_int ψ φ T 0).mul_const r),?_⟩
  rw [he,hf,integral_sub hw ((change_int ψ φ T 0).mul_const r),integral_mul_const,
    change_zero hs]
  unfold w
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  ring

end Window

end CLRT.Fisher

