module

public import CLRT.UpperStripBasic
public import CLRT.UpperStripContract
public import CLRT.UpperStripMoment
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace CLRT.Upper
open FirstOrder Conditional

variable {α : ℝ}

/-- `sec:logproof`. Bound the added rejection strip at every fixed T
by its width, uniformly in the observed length. -/
theorem conditional_strip (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (T : Fin (n+2) → ℝ) {w : ℝ} (hw : 0 < w) :
    (gaussian 0).real {S | 0 ≤ offset n α (S,T) ∧ offset n α (S,T) < w} ≤
      ((n+2:ℕ):ℝ) / (zStar hα)^2 * w := by
  let c := knownCritical n α (colSq T)
  let H := fun S => c - offset n α (S,T)
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have hc : (zStar hα)^2 < c :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right (colSq T) 0) hz
      (zStar_cdf hα)).1
  have hm : Measurable H := measurable_const.sub
    ((offset_measurable n hα).comp (measurable_id.prodMk measurable_const))
  have he : {S | 0 ≤ offset n α (S,T) ∧ offset n α (S,T) < w} =
      {S | c-w < H S ∧ H S ≤ c} := by
    ext S
    simp only [mem_ofPred_eq,H,sub_le_self_iff,sub_lt_sub_iff_left,and_comm]
  rw [he]
  refine (strip_mass (k := n+2) (by omega) (hz.trans hc) hw hm
    (fun r S => offset_scale n α r S T)).trans ?_
  calc
    _ ≤ ((n+2:ℕ):ℝ) * (w / (zStar hα)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hw.le hz hc.le) (by positivity)
    _ = _ := by ring

/-- `sec:logproof`. A variable-width strip with no discretization of q. -/
def strip (n : ℕ) (α γ l : ℝ) (p : Columns (n+2)) :=
  if 0 ≤ offset n α p ∧ offset n α p < Real.exp ((γ-l)*colSq p.2 / 2)
  then Real.exp (γ*colSq p.2 / 2) else 0

theorem strip_nonneg (n : ℕ) (α γ l : ℝ) (p : Columns (n+2)) :
    0 ≤ strip n α γ l p := by
  unfold strip
  split <;> positivity

private theorem strip_measurable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (γ l : ℝ) :
    Measurable (strip n α γ l) := by
  have hm := offset_measurable n hα
  unfold strip
  apply Measurable.ite
  · exact (measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm (by unfold colSq; fun_prop))
  · unfold colSq
    fun_prop
  · exact measurable_const

private theorem strip_slice (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (γ l : ℝ) (T : Fin (n+2) → ℝ) :
    (∫ S, strip n α γ l (S,T) ∂gaussian 0) ≤
      ((n+2:ℕ):ℝ) / (zStar hα)^2 * Real.exp ((2*γ-l) * colSq T / 2) := by
  let w := Real.exp ((γ-l)*colSq T/2)
  let A := {S | 0 ≤ offset n α (S,T) ∧ offset n α (S,T) < w}
  have hm := (offset_measurable n hα).comp (measurable_id.prodMk
    (measurable_const (a := T)))
  have hA : MeasurableSet A := (measurableSet_le measurable_const hm).inter
    (measurableSet_lt hm measurable_const)
  have he : (fun S => strip n α γ l (S,T)) =
      A.indicator (fun _ => Real.exp (γ*colSq T/2)) := by
    funext S
    simp [strip,A,indicator,w]
  rw [he,integral_indicator_const _ hA,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (conditional_strip n hα T
    (show 0 < w from Real.exp_pos _)) (Real.exp_pos _).le).trans_eq ?_
  unfold w
  rw [mul_assoc,← Real.exp_add]
  ring_nf

/-- `sec:logproof`. Integrability of the exponentially weighted strip.
The width exponent γ−l reduces the remaining exponent to 2γ−l. -/
theorem strip_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {γ l : ℝ} (hl : 2*γ-l < 1) :
    Integrable (strip n α γ l) (columnsLaw 0 0) := by
  have hm := strip_measurable n hα γ l
  have hab (p : Columns (n+2)) : ‖strip n α γ l p‖ = strip n α γ l p :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (strip_nonneg _ _ _ _ _))
  unfold columnsLaw
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun T => Integrable.of_bound
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Real.exp (γ*colSq T/2)) ?_
    refine ae_of_all _ fun S => ?_
    rw [hab]
    unfold strip
    split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · simp only [hab]
    refine ((central_integrable (n+2) hl).const_mul (((n+2:ℕ):ℝ) / (zStar hα)^2)).mono'
      hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    refine ae_of_all _ fun T => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => strip_nonneg _ _ _ _ _))]
    exact strip_slice n hα γ l T

/-- `sec:logproof`. The strip contribution is bounded by a central
Gaussian exponential moment times the width constant. -/
theorem strip_integral_le (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) {γ l : ℝ} (hl : 2*γ-l < 1) :
    (∫ p, strip n α γ l p ∂columnsLaw 0 0) ≤
      ((n+2:ℕ):ℝ) / (zStar hα)^2 * (Real.sqrt (1-(2*γ-l)))⁻¹ ^ (n+2) := by
  have hi := strip_integrable n hα hl
  unfold columnsLaw at hi ⊢
  rw [integral_prod_symm _ hi,← central_moment (n+2) hl,← integral_const_mul]
  exact integral_mono hi.integral_prod_right ((central_integrable (n+2) hl).const_mul _)
    (strip_slice n hα γ l)

end CLRT.Upper
