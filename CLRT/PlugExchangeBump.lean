module

public import CLRT.PlugShift
import Mathlib.MeasureTheory.Group.Prod
public import CLRT.PlugScatter
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.Plug
open Estimated
variable {n k m N : ℕ} {d c γ : ℝ} {A B K : Mat} {hγ : γ ∈ Ioo (0:ℝ) 1} {P : Pair N}


open scoped Classical

/-- One ball, with its diffuse density divided by the central density
of the projected Gram matrix. -/
def bump (k m : ℕ) (c d : ℝ) (A K : Mat) :=
  if K-A ∈ ball d then c / betaWeight k m K else 0

def Covered (k m : ℕ) (c d : ℝ) (A : Mat) :=
  ∀ E ∈ ball d, A+E ∈ domain ∧ c ≤ betaWeight k m (A+E)

theorem bump_measurable (k m : ℕ) (c d : ℝ) :
    Measurable (Function.uncurry (bump k m c d)) :=
  Measurable.ite ((ball_closed d).measurableSet.preimage (measurable_snd.sub measurable_fst))
    (measurable_const.div ((betaWeight_measurable _ _).comp measurable_snd)) measurable_const

theorem Covered.at_point (h : Covered k m c d A) (hK : K-A ∈ ball d) :
    K ∈ domain ∧ c ≤ betaWeight k m K := by
  simpa only [add_sub_cancel] using h _ hK

theorem Covered.bounds (h : Covered k m c d A) (hc : 0 < c) (K : Mat) :
    bump k m c d A K ∈ Icc (0:ℝ) 1 := by
  unfold bump
  split
  · next hK =>
      have he := (h.at_point hK).2
      have hp := hc.trans_le he
      exact ⟨div_nonneg hc.le hp.le,(div_le_one hp).mpr he⟩
  · exact left_mem_Icc.mpr zero_le_one

theorem Covered.integrable (h : Covered k m c d A) (hc : 0 < c) {F : Mat → ℝ}
    (hi : Integrable F (betaLaw k m)) :
    Integrable (fun K => bump k m c d A K * F K) (betaLaw k m) := by
  have hm : Measurable (bump k m c d A) := (bump_measurable k m c d).comp
    ((measurable_const (a := A)).prodMk measurable_id)
  refine hi.bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun K => ?_)
  rw [norm_eq_abs,abs_of_nonneg (h.bounds hc K).1]
  exact (h.bounds hc K).2

theorem Covered.integral (h : Covered k m c d A) (hc : 0 < c) (F : Mat → ℝ) :
    (∫ K, bump k m c d A K * F K ∂betaLaw k m) =
      c * ∫ E, F (A+E) ∂noise d := by
  have : (volume : Measure Mat).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [betaLaw,integral_withDensity_eq_integral_toReal_smul
    (betaWeight_measurable _ _).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun K hK => by
      have hx : K-A ∉ ball d := fun he => hK (h.at_point he).1
      simp [bump,hx]),
    ← integral_add_left_eq_self _ A,noise,← integral_indicator (ball_closed d).measurableSet,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  dsimp only
  rw [smul_eq_mul,bump,add_sub_cancel_left]
  by_cases he : E ∈ ball d
  · have hp := hc.trans_le (h E he).2
    rw [ite_eq_left he,indicator_of_mem he,ENNReal.toReal_ofReal hp.le]
    field_simp
  · simp [he]

def paired (k m : ℕ) (c d : ℝ) (A B K : Mat) :=
  (bump k m c d A K + bump k m c d B K)/2

theorem paired_bounds (hA : Covered k m c d A) (hB : Covered k m c d B)
    (hc : 0 < c) (K : Mat) : paired k m c d A B K ∈ Icc (0:ℝ) 1 := by
  have ⟨ha,ha'⟩ := hA.bounds hc K
  have ⟨hb,hb'⟩ := hB.bounds hc K
  unfold paired
  constructor <;> linarith

theorem paired_measurable (k m : ℕ) (c d : ℝ) {a b : ℝ → Mat}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : Mat × ℝ => paired k m c d (a p.2) (b p.2) p.1) :=
  (((bump_measurable k m c d).comp ((ha.comp measurable_snd).prodMk measurable_fst)).add
    ((bump_measurable k m c d).comp ((hb.comp measurable_snd).prodMk measurable_fst))).div_const 2

theorem paired_integrable (hA : Covered k m c d A) (hB : Covered k m c d B)
    (hc : 0 < c) {F : Mat → ℝ} (hi : Integrable F (betaLaw k m)) :
    Integrable (fun K => paired k m c d A B K * F K) (betaLaw k m) := by
  simpa only [Pi.add_apply,paired,div_mul_eq_mul_div,add_mul] using
    ((hA.integrable hc hi).add (hB.integrable hc hi)).div_const 2

theorem paired_integral (hA : Covered k m c d A) (hB : Covered k m c d B)
    (hc : 0 < c) {F : Mat → ℝ} (hi : Integrable F (betaLaw k m)) :
    (∫ K, paired k m c d A B K * F K ∂betaLaw k m) =
      c * (((∫ E, F (A+E) ∂noise d) + (∫ E, F (B+E) ∂noise d))/2) := by
  simp only [paired,div_mul_eq_mul_div,add_mul]
  rw [integral_div,integral_add (hA.integrable hc hi) (hB.integrable hc hi),
    hA.integral hc,hB.integral hc]
  ring

end CLRT.Plug

