module

public import CLRT.SwapRule
public import CLRT.FavorDefs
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

open Switch (F)
open Swap

/-- The signed change of decision after subtracting δ from the critical
probability. The input y is the squared signed projection. -/
def signed (Y δ y : ℝ) : ℝ :=
  (if F Y - δ < F y then 1 else 0) - (if F Y < F y then 1 else 0)

theorem signed_measurable {Ω : Type*} [MeasurableSpace Ω] {Y δ y : Ω → ℝ}
    (hY : Measurable Y) (hδ : Measurable δ) (hy : Measurable y) :
    Measurable (fun p => signed (Y p) (δ p) (y p)) := by
  have hf : Measurable F := (chiCalibration 0).continuous.measurable
  exact (Measurable.ite (measurableSet_lt ((hf.comp hY).sub hδ) (hf.comp hy))
    measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt (hf.comp hY) (hf.comp hy))
        measurable_const measurable_const)

private theorem pos_eq (h : 0 ≤ δ) :
    signed Y δ = (leftStrip Y δ).indicator 1 := by
  funext y
  simp only [signed,Set.indicator,leftStrip,mem_preimage,mem_Ioc,Pi.one_apply]
  split_ifs <;> norm_num
  all_goals grind

private theorem neg_eq (h : δ ≤ 0) :
    signed Y δ = -(rightStrip Y (-δ)).indicator 1 := by
  funext y
  simp only [signed,Set.indicator,rightStrip,mem_preimage,mem_Ioc,Pi.one_apply,
    Pi.neg_apply,← sub_eq_add_neg]
  split_ifs <;> norm_num
  all_goals grind

theorem signed_abs (Y δ y : ℝ) : |signed Y δ y| ≤ 1 := by
  unfold signed
  split_ifs <;> norm_num

theorem signed_int (Y δ : ℝ) : Integrable (signed Y δ) (chiSqLaw 1) :=
  Integrable.of_bound
    (signed_measurable measurable_const measurable_const measurable_id).aestronglyMeasurable 1
    (ae_of_all _ fun y => (norm_eq_abs _).trans_le (signed_abs Y δ y))

theorem signed_mass (h : Strips c C K Y |δ|) :
    (∫ y, signed Y δ y ∂chiSqLaw 1) = δ ∧
    (∫ y, |signed Y δ y| ∂chiSqLaw 1) = |δ| := by
  rcases le_total 0 δ with hp|hp
  · rw [abs_of_nonneg hp] at h ⊢
    have he (y : ℝ) : |signed Y δ y| = signed Y δ y := by
      rw [pos_eq hp]; simp [Set.indicator]; split <;> simp
    simp_rw [he,pos_eq hp,integral_indicator_one (left_measurable Y δ),h.left_mass,and_self]
  · rw [abs_of_nonpos hp] at h ⊢
    have he (y : ℝ) : |signed Y δ y| = -signed Y δ y := by
      rw [neg_eq hp]; simp [Set.indicator]; split <;> simp
    simp_rw [he,neg_eq hp,Pi.neg_apply,neg_neg,integral_neg,
      integral_indicator_one (right_measurable Y (-δ)),h.right_mass,neg_neg,and_self]

theorem signed_support (h : Strips c C K Y |δ|) (hy : signed Y δ y ≠ 0) :
    y ∈ Icc (c/2) (2*C) ∧ |y-Y| ≤ K*|δ| := by
  apply h.localization
  rcases le_total 0 δ with hp|hp
  · left
    rw [abs_of_nonneg hp]
    by_contra hx
    exact hy (by rw [pos_eq hp,indicator_of_notMem hx])
  · right
    rw [abs_of_nonpos hp]
    by_contra hx
    exact hy (by rw [neg_eq hp,Pi.neg_apply,indicator_of_notMem hx,neg_zero])

/-- A signed movement of the cutoff has first-order term δ times the
weight at Y. Its second-order error only uses a slope bound on the
portion of the strip where decisions differ. -/
theorem signed_weighted {g : ℝ → ℝ} {L : ℝ}
    (h : Strips c C K Y |δ|) (hg : Measurable g)
    (hl : ∀ y ∈ Icc (c/2) (2*C), |y-Y| ≤ K*|δ| → |g y - g Y| ≤ L*|δ|) :
    Integrable (fun y => signed Y δ y * g y) (chiSqLaw 1) ∧
    |(∫ y, signed Y δ y * g y ∂chiSqLaw 1) - δ * g Y| ≤ L * δ^2 := by
  have hm := signed_measurable (Y := fun _ : ℝ => Y) (δ := fun _ => δ)
    measurable_const measurable_const measurable_id
  have hb (y : ℝ) :
      ‖signed Y δ y * (g y - g Y)‖ ≤ |signed Y δ y| * (L*|δ|) := by
    by_cases hy : signed Y δ y = 0
    · simp [hy]
    obtain ⟨hm,h'⟩ := signed_support h hy
    rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hl y hm h') (abs_nonneg _)
  have hi := (signed_int Y δ).abs.mul_const (L*|δ|)
  have hi' := (signed_int Y δ).mul_const (g Y)
  have hu : Integrable (fun y => signed Y δ y * g y) (chiSqLaw 1) :=
    ((hi.mono' (hm.mul (hg.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ hb)).add hi').congr
        (ae_of_all _ fun y => by simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq,mul_sub,sub_add_cancel])
  refine ⟨hu,?_⟩
  have he := norm_integral_le_of_norm_le hi (ae_of_all _ hb)
  simp only [mul_sub] at he
  rw [integral_sub hu hi',integral_mul_const,(signed_mass h).1,norm_eq_abs,
    integral_mul_const,(signed_mass h).2] at he
  exact he.trans_eq (by rw [mul_left_comm,← sq,sq_abs])

end CLRT.Favor

