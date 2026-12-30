module

public import CLRT.AnnulusQProduct
public import CLRT.AnnulusQTriangular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linearity of the boundary coefficient in Appendix F, `sec:rapid`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace CLRT.Annulus
open Finset (range)
open scoped ContDiff
variable {J : ℕ}

namespace Critical
variable {n m : ℕ}

open Conditional (gaussian)
open MeasureTheory

private def qKernel (f : ℝ → ℝ) (t c : ℝ) (Z : Fin (n+2) → ℝ) :=
  let V := shifted t Z
  t^2*(f (strength V)*V 1^2 - c/(t^2+c)*(f (strength V)*V 0^2))

private theorem qIntegral (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hs : ∀ r > R, f r = 0) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Integrable (qKernel (n:=n) f t c) (gaussian 0) ∧
    (∫ Z, qKernel (n:=n) f t c Z ∂gaussian 0) = quadraticCoeff (heat n f) t c := by
  have hp := positive_radial hf hs
  have hn := positive_radial hf.neg (R:=R) (fun r hr => by simp [hs r hr])
  obtain ⟨hi,he⟩ := heat_parallel_sub n hp hn ht
  obtain ⟨hj,hb⟩ := heat_perp_sub n hp hn ht
  have heq : (fun r => max (f r) 0) - (fun r => max ((-f) r) 0) = f := by
    ext r
    simp only [Pi.sub_apply,Pi.neg_apply]
    rcases le_total (f r) 0 with hh|hh
    · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]; ring
    · rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh),sub_zero]
  rw [heq] at hi he hj hb
  refine ⟨(hj.sub (hi.const_mul (c/(t^2+c)))).const_mul (t^2),?_⟩
  unfold qKernel
  rw [integral_const_mul,integral_sub hj (hi.const_mul _),integral_const_mul,hb,he]
  rfl


private theorem qIntegral_sum (n : ℕ) (J : ℕ) (a : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i ≤ J, Continuous (f i)) {R : ℝ}
    (hs : ∀ i ≤ J, ∀ r > R, f i r = 0) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    quadraticCoeff (heat n (fun r => ∑ i ∈ range (J+1), a i * f i r)) t c =
      ∑ i ∈ range (J+1), a i * quadraticCoeff (heat n (f i)) t c := by
  let F := fun r => ∑ i ∈ range (J+1), a i * f i r
  have hi (i : ℕ) (hi : i ∈ range (J+1)) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hF : Continuous F := continuous_finsetSum _ fun i h =>
    continuous_const.mul (hf i (hi i h))
  have hF' (r : ℝ) (hr : R < r) : F r = 0 := Finset.sum_eq_zero fun i h =>
    mul_eq_zero_of_right _ (hs i (hi i h) r hr)
  have he (Z : Fin (n+2) → ℝ) : qKernel F t c Z =
      ∑ i ∈ range (J+1), a i * qKernel (f i) t c Z := by
    simp only [qKernel,F,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← (qIntegral n hF hF' ht c).2,funext he,
    integral_finsetSum _ (fun i h =>
      (qIntegral n (hf i (hi i h)) (hs i (hi i h)) ht c).1.const_mul (a i))]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [integral_const_mul,(qIntegral n (hf i (hi i h)) (hs i (hi i h)) ht c).2]


/-- `sec:rapid`, F.3. Use compact support before differentiating and
then sum the signed coefficients, with a common taper radius. -/
theorem qLinear (n : ℕ) {P : ℕ → ℝ → ℝ} (h : ∀ j ≤ J, Continuous (P j))
    (M : ℕ) {B t : ℝ} (hB : 0 < B) (ht : 0 < t) (c : ℝ) :
    quadraticCoeff (heat n (tapered J M P B)) t c =
      ∑ j ∈ range (J+1), (1/B^2)^j *
        quadraticCoeff (heat n (scaled (P j) B (B^M/B))) t c := by
  have he : B*(B^M/B) = B^M := mul_div_cancel₀ _ hB.ne'
  let F := fun j => scaled (P j) B (B^M/B)
  have hf (j : ℕ) (hj : j ≤ J) : Continuous (F j) :=
    (taper_smooth _).continuous.mul ((h j hj).comp (continuous_id.div_const _))
  have hs (j : ℕ) (_ : j ≤ J) (r : ℝ) (hr : 2*B^M < r) : F j r = 0 := by
    simp only [F,scaled,he,taper_eq_zero (pow_pos hB M) hr.le,zero_mul]
  have heq : tapered J M P B = fun r => ∑ j ∈ range (J+1), (1/B^2)^j * F j r := by
    ext r
    simp only [tapered,assembled,F,scaled,he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact qIntegral_sum n J _ F hf hs ht c

end Critical
end CLRT.Annulus
