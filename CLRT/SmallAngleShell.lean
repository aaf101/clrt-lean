module

public import CLRT.SmallAngleIntegral
public import CLRT.UpperDisagreement
public import CLRT.UpperStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central shell and strip estimate of `sec:logproof`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology CLRT.Volterra CLRT.FirstOrder
namespace CLRT.Upper
open Conditional (gaussian)
variable {k n : ℕ} {α j w l γ : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}


def shell (k : ℕ) (j : ℝ) := {p : Columns k | colSq p.2 ∈ Ico j (j+1)}
def narrow (n : ℕ) (α j w : ℝ) := {p ∈ shell (n+2) j | offset n α p ∈ Icc 0 w}

theorem shell_meas (k : ℕ) (j : ℝ) : MeasurableSet (shell k j) := by
  exact (show Measurable (fun p : Columns k => colSq p.2) by unfold colSq; fun_prop)
    measurableSet_Ico

theorem narrow_meas (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (j w : ℝ) :
    MeasurableSet (narrow n α j w) :=
  (shell_meas _ _).inter ((offset_measurable n hα) measurableSet_Icc)

private theorem mgf_tail (ht : 0 ≤ γ) (hγ : γ < 1) (k : ℕ) :
    (gaussian 0).real {T : Fin k → ℝ | j ≤ colSq T} ≤
      Real.exp (-(γ*j/2)) * (Real.sqrt (1-γ))⁻¹ ^ k := by
  let S := {T : Fin k → ℝ | j ≤ colSq T}
  have hm : MeasurableSet S := measurableSet_le measurable_const
    (show Measurable (colSq (ι:=Fin k)) by unfold colSq; fun_prop)
  have hh (T : Fin k → ℝ) :
      S.indicator (fun _ => 1) T ≤ Real.exp (-(γ*j/2))*Real.exp (γ*colSq T/2) := by
    by_cases hT : T ∈ S
    · rw [indicator_of_mem hT,← Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left (show j ≤ colSq T from hT) ht]
    · rw [indicator_of_notMem hT]
      positivity
  have h := integral_mono ((integrable_const (1:ℝ)).indicator hm)
    ((central_integrable k hγ).const_mul (Real.exp (-(γ*j/2)))) hh
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one,integral_const_mul,central_moment k hγ] at h
  exact h

/-- The radial shell mass in `sec:logproof` is bounded by a polynomial
in its lower endpoint times the central Gaussian exponential. -/
theorem shell_tail (k : ℕ) (hj : 0 ≤ j) :
    (gaussian 0).real {T : Fin k → ℝ | j ≤ colSq T} ≤
      Real.exp (1/2) * (1+j)^k * Real.exp (-j/2) := by
  let γ := 1-1/(1+j)
  have hp : 0 < 1+j := by positivity
  have h₀ : 0 ≤ γ := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hγ : γ < 1 := sub_lt_self _ (by positivity)
  have he : -(γ*j/2) ≤ 1/2 + -j/2 := by
    unfold γ
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(div_le_one hp).mpr (show j ≤ 1+j by linarith)]
  have hr : (Real.sqrt (1-γ))⁻¹ ≤ 1+j := by
    rw [show 1-γ = (1+j)⁻¹ by unfold γ; ring,Real.sqrt_inv,inv_inv,Real.sqrt_le_iff]
    exact ⟨hp.le,by nlinarith⟩
  refine (mgf_tail h₀ hγ k).trans ((mul_le_mul (Real.exp_le_exp.mpr he)
    (pow_le_pow_left₀ (by positivity) hr k) (by positivity) (by positivity)).trans_eq ?_)
  rw [Real.exp_add]
  ring


def stripConstant (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :=
  2 * ((n+2:ℕ):ℝ) / (zStar hα)^2

theorem stripConstant_pos (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) : 0 < stripConstant n hα := by
  have h := (zStar_spec hα).1
  unfold stripConstant
  positivity

private theorem strip_column (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (j : ℝ) (hw : 0 < w)
    (T : Fin (n+2) → ℝ) :
    (∫ S, (narrow n α j w).indicator (fun _ => (1:ℝ)) (S,T) ∂gaussian 0) ≤
      {T : Fin (n+2) → ℝ | j ≤ colSq T}.indicator (fun _ => stripConstant n hα * w) T := by
  let E := (fun S => (S,T)) ⁻¹' narrow n α j w
  have hE : MeasurableSet E := (measurable_id.prodMk measurable_const) (narrow_meas n hα j w)
  have he : (fun S => (narrow n α j w).indicator (fun _ => (1:ℝ)) (S,T)) =
      E.indicator (fun _ => 1) := by
    ext S
    by_cases h : S ∈ E
    · exact (indicator_of_mem (show (S,T) ∈ narrow n α j w from h) _).trans
        (indicator_of_mem h (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem (show (S,T) ∉ narrow n α j w from h) _).trans
        (indicator_of_notMem h (fun _ => (1:ℝ))).symm
  rw [he,integral_indicator_const _ hE,smul_eq_mul,mul_one]
  by_cases hh : j ≤ colSq T
  · rw [indicator_of_mem (show T ∈ {T | j ≤ colSq T} from hh)]
    have hs : E ⊆ {S | 0 ≤ offset n α (S,T) ∧ offset n α (S,T) < 2*w} :=
      fun _ h => ⟨h.2.1,h.2.2.trans_lt (by linarith)⟩
    refine (measureReal_mono hs).trans ((conditional_strip n hα T (by positivity)).trans_eq ?_)
    unfold stripConstant
    ring
  · have h₀ : E = ∅ := eq_empty_of_forall_notMem fun _ h => hh h.1.1
    rw [indicator_of_notMem (show T ∉ {T | j ≤ colSq T} from hh),h₀,measureReal_empty]


/-- `sec:logproof`. The nonnegative boundary strip in a central shell
costs at most a constant times its width and the radial shell estimate. -/
theorem strip_shell (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hj : 0 ≤ j) (hw : 0 < w) :
    (columnsLaw 0 0).real (narrow n α j w) ≤
      stripConstant n hα * Real.exp (1/2) * (1+j)^(n+2) * Real.exp (-j/2) * w := by
  have hi := (integrable_const (μ:=columnsLaw 0 0) (1:ℝ)).indicator (narrow_meas n hα j w)
  have hm : MeasurableSet {T : Fin (n+2) → ℝ | j ≤ colSq T} :=
    measurableSet_le measurable_const (show Measurable (colSq (ι:=Fin (n+2))) by
      unfold colSq; fun_prop)
  have hh := integral_mono hi.integral_prod_right
    ((integrable_const _).indicator hm) (strip_column n hα j hw)
  rw [← integral_prod_symm _ hi,integral_indicator_const _ (narrow_meas n hα j w),
    integral_indicator_const _ hm,smul_eq_mul,smul_eq_mul,mul_one] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (shell_tail (n+2) hj)
    (mul_nonneg (stripConstant_pos n hα).le hw.le)).trans_eq ?_)
  ring

private theorem outside_strip (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hl : 0 < l) (hw : 0 < w) (p : Columns (n+2)) :
    (shell (n+2) j).indicator (positive n hα ψ) p ≤
      (narrow n α j w).indicator (fun _ => 1) p +
        (Real.exp (-(l*j/2))/w)*loss n hα ψ l p := by
  obtain ⟨h₀,h₁⟩ := positive_mem n hα ψ p
  have h₂ : 0 ≤ Real.exp (-(l*j/2))/w * loss n hα ψ l p := by unfold loss; positivity
  have h₃ : 0 ≤ (narrow n α j w).indicator (fun _ => (1:ℝ)) p :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hp : p ∈ shell (n+2) j
  · rw [indicator_of_mem hp]
    rcases h₀.eq_or_lt with he|he
    · exact he.symm.trans_le (add_nonneg h₃ h₂)
    by_cases hm : offset n α p ≤ w
    · rw [indicator_of_mem (show p ∈ narrow n α j w from
        ⟨hp,offset_nonneg n hα ψ p he,hm⟩)]
      exact h₁.trans (le_add_of_nonneg_right h₂)
    refine le_add_of_nonneg_of_le h₃ ?_
    have hg := Real.exp_le_exp.mpr (show l*j/2 ≤ l*colSq p.2/2 by
      linarith only [mul_le_mul_of_nonneg_left hp.1 hl.le])
    unfold loss
    rw [Real.exp_neg]
    field_simp
    have hn := (le_of_not_ge hm).trans (le_abs_self _)
    rw [mul_comm _ w]
    exact mul_le_mul hn hg (Real.exp_pos _).le (abs_nonneg _)
  rw [indicator_of_notMem hp]
  exact add_nonneg h₃ h₂

theorem positive_int (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (μ : Measure (Columns (n+2))) [IsFiniteMeasure μ] : Integrable (positive n hα ψ) μ := by
  exact (integrable_const (1:ℝ)).mono' (positive_measurable n hα ψ).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (positive_mem _ _ _ _).1]
                             exact (positive_mem _ _ _ _).2)


theorem shell_split (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hl : 0 < l) (hj : 0 ≤ j) (hw : 0 < w)
    (hi : Integrable (loss n hα ψ l) (columnsLaw 0 0)) :
    (∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0) ≤
      stripConstant n hα * Real.exp (1/2) * (1+j)^(n+2) * Real.exp (-j/2) * w +
      (Real.exp (-(l*j/2))/w) * ∫ p, loss n hα ψ l p ∂columnsLaw 0 0 := by
  have hi₁ := (positive_int n hα ψ (columnsLaw 0 0)).indicator (shell_meas _ j)
  have hi₂ := (integrable_const (μ:=columnsLaw 0 0) (1:ℝ)).indicator (narrow_meas n hα j w)
  have hh := integral_mono hi₁ (hi₂.add (hi.const_mul _)) (outside_strip n hα ψ hl hw)
  rw [integral_indicator (shell_meas _ _), integral_add' hi₂ (hi.const_mul _),
    integral_indicator_const _ (narrow_meas n hα j w),smul_eq_mul,mul_one,
    integral_const_mul] at hh
  exact hh.trans (add_le_add_left (strip_shell n hα hj hw) _)

private theorem simplify_split {Z K : ℝ} (hK : 0 < K) (hj : 0 ≤ j) (n : ℕ) :
    Z * (1+j)^(n+2) * Real.exp (-j/2) * Real.exp (-(l-1)*j/4) +
      (Real.exp (-(l*j/2))/Real.exp (-(l-1)*j/4))*K ≤
    (Z+K) * (1+j)^(n+2) * Real.exp (-(1+l)*j/4) := by
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, ← Real.exp_sub,
    show -j/2 + -(l-1)*j/4 = -(1+l)*j/4 by ring,
    show -(l*j/2) - -(l-1)*j/4 = -(1+l)*j/4 by ring,
    add_mul,add_mul]
  apply add_le_add le_rfl
  rw [mul_comm _ K, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith))) hK.le

/-- `sec:logproof`, J.7. With w = exp(−(l−1)j/4), the two errors have
the same exponent. The constant is uniform over the entire comparison class. -/
theorem LossBound.shell_upper {C : Coordinates} (h : LossBound C n hα)
    (hl : l ∈ Ioo (1:ℝ) 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ, Rates.feasible C n hα ψ → ∀ j : ℝ, 0 ≤ j →
      (∫ p in shell (n+2) j, positive n hα ψ p ∂columnsLaw 0 0) ≤
        K * (1+j)^(n+2) * Real.exp (-(1+l)*j/4) := by
  obtain ⟨K,hK,hb⟩ := h l hl
  have hs := stripConstant_pos n hα
  refine ⟨stripConstant n hα * Real.exp (1/2)+K,by positivity,?_⟩
  intro ψ hψ j hj
  obtain ⟨hi,he⟩ := hb ψ hψ
  refine (shell_split n hα ψ (zero_lt_one.trans hl.1) hj
    (Real.exp_pos (-(l-1)*j/4)) hi).trans ?_
  exact (add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _).trans
    (simplify_split hK hj n)

end CLRT.Upper
