module

public import CLRT.FisherGeometry
public import CLRT.HighRateDefs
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

open Conditional (gaussian)
open Rates

def change (ψ φ : Test (Columns k)) (T S : Fin k → ℝ) :=
  ψ.reject (S,T) - φ.reject (S,T)

def sGain (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a : ℝ) (T : Fin k → ℝ) :=
  ∫ S, change ψ φ T S ∂gaussian (a • u)

def pair (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a : ℝ) (T : Fin k → ℝ) :=
  sGain ψ φ u a T + sGain ψ φ u (-a) T

theorem change_meas (ψ φ : Test (Columns k)) (T : Fin k → ℝ) :
    Measurable (change ψ φ T) :=
  (ψ.measurable.sub φ.measurable).comp (measurable_id.prodMk measurable_const)

theorem change_abs (ψ φ : Test (Columns k)) (T S : Fin k → ℝ) : |change ψ φ T S| ≤ 1 := by
  unfold change
  obtain ⟨h₁,h₂⟩ := ψ.bounds (S,T)
  obtain ⟨h₃,h₄⟩ := φ.bounds (S,T)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem change_int (ψ φ : Test (Columns k)) (T m : Fin k → ℝ) :
    Integrable (change ψ φ T) (gaussian m) :=
  Integrable.of_bound (change_meas ψ φ T).aestronglyMeasurable 1
    (ae_of_all _ fun S => by rw [norm_eq_abs]; exact change_abs ψ φ T S)

theorem pair_le_two (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a : ℝ) (T : Fin k → ℝ) :
    pair ψ φ u a T ≤ 2 := by
  have h (a : ℝ) : sGain ψ φ u a T ≤ 1 := by
    have h' := integral_mono (change_int ψ φ T (a • u)) (integrable_const (1:ℝ))
      (fun S => (le_abs_self _).trans (change_abs ψ φ T S))
    simpa only [sGain,integral_const,probReal_univ,one_smul] using h'
  unfold pair
  linarith only [h a,h (-a)]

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

def sCentered (ψ φ : Test (Columns k)) (u : Fin k → ℝ) (a c : ℝ) (T S : Fin k → ℝ) :=
  let v := lineUnit T
  change ψ φ T S * centered (a*colDot v u) c ((colDot v S)^2) (a*cross v u S)

private theorem raw_identity (ψ φ : Test (Columns k)) (T u S : Fin k → ℝ) (a c : ℝ)
    (hψ : invariant ψ) (hφ : invariant φ) (H : Vec k ≃ₗᵢ[ℝ] Vec k) (hT : rotate H T = T)
    (hr : colDot u (rotate H S) = colDot (lineUnit T) u * colDot (lineUnit T) S -
      cross (lineUnit T) u S) :
    sCentered ψ φ u a c T S = (raw ψ φ T u a S + raw ψ φ T u a (rotate H S))/2 -
      change ψ φ T S * cosh (a*colDot (lineUnit T) u * √c) := by
  let v := lineUnit T
  have he : change ψ φ T (rotate H S) = change ψ φ T S := by
    have h := hψ H S T
    have h' := hφ H S T
    rw [hT] at h h'
    exact congrArg₂ (· - ·) h h'
  have hm : cosh (a*colDot v u * √((colDot v S)^2)) =
      cosh (a*colDot v u * colDot v S) := by
    rw [sqrt_sq_eq_abs]
    rcases le_total 0 (colDot v S) with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,mul_neg,cosh_neg]
  unfold sCentered centered raw
  dsimp only
  rw [he,hr,hm]
  have h₁ : a*colDot u S = a*colDot v u * colDot v S + a*cross v u S := by
    unfold cross
    ring
  rw [show a * (colDot (lineUnit T) u * colDot (lineUnit T) S - cross (lineUnit T) u S) =
      a*colDot v u * colDot v S - a*cross v u S by unfold v; ring,
      h₁,cosh_add,cosh_sub]
  unfold v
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

/-- With constant directional weights in `eq:fisher`, invariance lets
one take the reflection in the observed line at each fixed T. The reference
value is allowed to depend on T by conditional similarity. -/
theorem pair_eq (ψ φ : Test (Columns k)) (T u : Fin k → ℝ) (a c : ℝ)
    (hψ : invariant ψ) (hφ : invariant φ) (hu : colSq u = 1) (hT : 0 < colSq T)
    (hs : conditionalRejection ψ T = conditionalRejection φ T) :
    Integrable (sCentered ψ φ u a c T) (gaussian 0) ∧
      pair ψ φ u a T = 2*exp (-(a^2)/2) * ∫ S, sCentered ψ φ u a c T S ∂gaussian 0 := by
  obtain ⟨H,ht,hr⟩ := reflected T hT
  obtain ⟨hi,he⟩ := pair_raw ψ φ T u a hu
  let f := raw ψ φ T u a
  let g := fun S => f (rotate H S)
  let r := cosh (a*colDot (lineUnit T) u * √c)
  have hm : Integrable f ((gaussian 0).map (rotate H)) := by rw [rotate_gaussian];exact hi
  have hg : Integrable g (gaussian 0) := hm.comp_measurable (rotate_measurable H)
  have he' : (∫ S, g S ∂gaussian 0) = ∫ S, f S ∂gaussian 0 := by
    unfold g
    rw [← integral_map (rotate_measurable H).aemeasurable hm.aestronglyMeasurable,rotate_gaussian]
  have hfun : sCentered ψ φ u a c T = fun S => (f S + g S)/2 - change ψ φ T S * r :=
    funext fun S => raw_identity ψ φ T u S a c hψ hφ H ht (hr u S)
  have hi' : Integrable f (gaussian 0) := hi
  have hh : Integrable (fun S => (f S + g S)/2) (gaussian 0) := (hi'.add hg).div_const _
  rw [hfun]
  constructor
  · exact ((hi'.add hg).div_const _).sub ((change_int ψ φ T 0).mul_const _)
  · rw [he,integral_sub hh ((change_int ψ φ T 0).mul_const r),
      integral_mul_const,change_zero hs,integral_div,integral_add hi' hg,he']
    unfold f
    ring

end CLRT.Fisher

