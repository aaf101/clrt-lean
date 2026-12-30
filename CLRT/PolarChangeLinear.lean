module

public import CLRT.PolarChangePatch
public import CLRT.FavorPrimitive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Favor
open Real Oracle FirstOrder
open Conditional (gaussian)
variable {n k : ℕ} {α a b q y d c C t A Y δ K : ℝ}

variable {x ε : ℝ}

private theorem int_odd (f : (Fin k → ℝ) → ℝ) (hm : Measurable f)
    (ho : ∀ v, f (-v) = -f v) : (∫ v, f v ∂directions k) = 0 := by
  have hn : (directions k).map (fun v => -v) = directions k :=
    directions_rotate (LinearIsometryEquiv.neg ℝ (E := Vec k))
  have hh := integral_map_of_stronglyMeasurable (μ := directions k)
    (show Measurable (fun v : Fin k → ℝ => -v) by fun_prop) hm.stronglyMeasurable
  rw [hn] at hh
  simp_rw [ho,integral_neg] at hh
  linarith

theorem int_width (w : Fin k → ℝ) (r : ℝ) :
    (∫ v, r * colDot w v ∂directions k) = 0 :=
  int_odd _ (by unfold colDot; fun_prop) (by intro v; simp [colDot])

/-- Average the first-order term over the tangent sphere. The sign-even
part of the likelihood in v cancels because the shift in mass is odd. -/
theorem int_leading (w m : Fin (n+1) → ℝ) (hm : colSq m = 1 - x^2)
    (hd : 0 ≤ d) (a Y r : ℝ) :
    (∫ v, (r * colDot w v) * axialWeight a d x (colDot m v) Y ∂directions (n+1)) =
      r * colDot w m * slope n a d (sqrt Y) x := by
  let F := fun v => colDot w v * cosh (a*sqrt d*colDot m v)
  let G := fun v => colDot w v * sinh (a*sqrt d*colDot m v)
  have hF : Continuous F := by unfold F colDot; fun_prop
  have hG : Continuous G := by unfold G colDot; fun_prop
  have h0 : (∫ v, F v ∂directions (n+1)) = 0 :=
    int_odd _ hF.measurable (by intro v; simp [F,colDot])
  have hh (v : Fin (n+1) → ℝ) :
      (r * colDot w v) * axialWeight a d x (colDot m v) Y =
        r*cosh (a*sqrt Y*x) * F v + r*sinh (a*sqrt Y*x) * G v := by
    rw [axialWeight,mul_add,cosh_add]
    unfold F G
    rw [mul_assoc a (sqrt d),mul_assoc a (sqrt Y)]
    ring
  have ht := transverse n w m (a*sqrt d)
  rw [hm,mul_pow,sq_sqrt hd] at ht
  simp_rw [hh]
  rw [integral_add ((int_unit 0 hF.continuousOn).const_mul _)
    ((int_unit 0 hG.continuousOn).const_mul _),integral_const_mul,h0,mul_zero,
    zero_add,integral_const_mul]
  unfold G slope
  rw [ht]
  ring

private theorem int_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hi : Integrable F μ) (hj : Integrable G μ)
    {c : ℝ} (h : ∀ᵐ v ∂μ, |F v - G v| ≤ c) :
    |(∫ v, F v ∂μ) - ∫ v, G v ∂μ| ≤ c := by
  rw [← integral_sub hi hj]
  have hh := abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi.sub hj).abs (integrable_const c) h)
  simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hh

variable {M B η : ℝ}

theorem local_bounds {hα : α ∈ Ioo (0:ℝ) 1} (h : ChangeWindow n hα B M η)
    (ht : 2 ≤ t) (hε : ε ∈ Icc (0:ℝ) η) (ha : 0 ≤ a)
    {w m : Fin (n+1) → ℝ} (hw : colSq w ≤ B) (hm : colSq m = 1 - x^2)
    (hd : d ∈ Icc (1:ℝ) 2)
    (hi : Integrable (fun v => localChange n α ε t a x w m (v,d)) (directions (n+1))) :
    let J := ∫ v, localChange n α ε t a x w m (v,d) ∂directions (n+1)
    |J - ε/t * colDot w m * slope n a d (sqrt (threshold n α t d)) x| ≤
      errorCost (zStar hα) M a (sqrt (1-x^2)) t * (ε^2 / t^2 * colSq w) ∧
    |J| ≤ ε*M * crudeCost (zStar hα) M a := by
  intro J
  have hM : 0 < M := by linarith only [h.min]
  have htp : 0 < t := by linarith
  have hx : |x| ≤ 1 := by
    have hh : 0 ≤ colSq m := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_abs x]
  have hs : sqrt (1 - x^2) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hu (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :=
    patch_approx h ht hd ha hx (show |colDot m v| ≤ sqrt (1 - x^2) by
      rw [← hm]; exact dot_unit _ _ hv) hs (h.width ht hε hw hv).1 (h.width ht hε hw hv).2
  have hW (v : Fin (n+1) → ℝ) (hv : colSq v = 1) :
      (ε/t * colDot w v)^2 ≤ ε^2/t^2 * colSq w ∧ |ε/t * colDot w v| ≤ ε*M := by
    constructor
    · rw [mul_pow,div_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sq_le_sq.mpr ((dot_unit _ _ hv).trans_eq
        (abs_of_nonneg (sqrt_nonneg _)).symm)).trans_eq
          (sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have hr := (dot_unit w v hv).trans ((sqrt_le_sqrt hw).trans h.bound)
      rw [abs_mul,abs_of_nonneg (div_nonneg hε.1 htp.le)]
      exact mul_le_mul (div_le_self hε.1 (by linarith)) hr (abs_nonneg _) hε.1
  constructor
  · rw [← int_leading w m hm (zero_le_one.trans hd.1) a (threshold n α t d) (ε/t)]
    apply int_error hi (int_unit 0 (by unfold axialWeight colDot; fun_prop))
    filter_upwards [directions_unit (0:Fin (n+1))] with v hv
    simp only [localChange,hd,ite_true]
    exact (hu _ hv).1.trans (mul_le_mul_of_nonneg_left (hW _ hv).1
      (errorCost_nonneg (zStar_spec hα).1 h.min ha _ _))
  · conv_lhs =>
      arg 1
      rw [← sub_zero J,← int_width w (ε/t)]
    apply int_error hi (int_unit 0 (by unfold colDot; fun_prop))
    filter_upwards [directions_unit (0:Fin (n+1))] with v hv
    simp only [localChange,hd,ite_true]
    exact (hu _ hv).2.trans (mul_le_mul_of_nonneg_right (hW _ hv).2
      (by unfold crudeCost; positivity))

end CLRT.Favor

