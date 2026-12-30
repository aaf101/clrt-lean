module

public import CLRT.SwapInterval
public import CLRT.SwapCosh
public import CLRT.SwapResidual
public import CLRT.SwitchLaw

/-!
# Conditional power cost of the interval exchange in Appendix `sec:logproof`

Keep the shift of the projection separate from the shift of the residual.
The two Gaussian exponents recombine to give the full cost in a.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set ProbabilityTheory
namespace CLRT.Swap
open Conditional Oracle

variable {n : ℕ} {c C K w : ℝ} {Y : ℝ → ℝ}

private def exchange (Y : ℝ → ℝ) (w : ℝ) (p : ℝ × ℝ) :=
  if p.2 ∈ Icc (1:ℝ) 2 then delta (Y p.2) w p.1 else 0

private theorem exchange_meas (hY : Measurable Y) (w : ℝ) : Measurable (exchange Y w) :=
  Measurable.ite (measurable_snd measurableSet_Icc)
    (delta_measurable_apply (hY.comp measurable_snd) measurable_const measurable_fst)
    measurable_const

private theorem exchange_int {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {p : ℝ × ℝ → ℝ × ℝ} (h : Measurable p) (hY : Measurable Y) (w : ℝ) :
    Integrable (fun z => exchange Y w (p z)) μ := by
  refine Integrable.of_bound ((exchange_meas hY w).comp h).aestronglyMeasurable 1
    (ae_of_all _ fun z => ?_)
  simp only [Real.norm_eq_abs,exchange]
  split
  · exact delta_abs _ _ _
  · simp


private theorem shift_cost {A a B : ℝ} (ha : |A| ≤ |a|) (hc : 0 < c)
    (h : Strips c C K B w) :
    |∫ x, delta B w (x^2) ∂gaussianReal A 1| ≤
      exp (-(A^2)/2) * (2*K * (a^2 * exp (2*(|a| * √(2*C)))) * w^2) := by
  have hm : Measurable (delta B w) :=
    delta_measurable_apply measurable_const measurable_const measurable_id
  have hb := h.cutoff
  rw [signed_shift A _ hm (delta_abs _ _),abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply h.weighted (by fun_prop) (by positivity)
  intro y hy
  exact cosh_lipschitz ha ⟨by linarith [hy.1],hy.2⟩
    ⟨hc.le.trans hb.1,by linarith [hb.1,hb.2]⟩


private theorem projected_cost (v m : Fin (n+1) → ℝ) (hv : colSq v = 1) {a : ℝ}
    (ha : colSq m = a^2) (hc : 0 < c) (hY : Measurable Y)
    (h : ∀ d ∈ Icc (1:ℝ) 2, Strips c C K (Y d) w) :
    |∫ S, exchange Y w ((colDot v S)^2,perp v S) ∂gaussian m| ≤
      ((gaussian m).map (perp v)).real (Icc 1 2) *
      (exp (-(colDot v m)^2/2) * (2*K * (a^2 * exp (2*(|a| * √(2*C)))) * w^2)) := by
  let D := fun p : ℝ × ℝ => (p.1^2,p.2)
  let μ := gaussianReal (colDot v m) 1
  let ν := (gaussian m).map (perp v)
  have hd : Measurable D := by unfold D; fun_prop
  have hm : Measurable (fun S => (colDot v S,perp v S)) := by
    unfold perp colDot colSq
    fun_prop
  have hi : Integrable (fun z => exchange Y w (D z)) (μ.prod ν) := exchange_int hd hY w
  have he : (∫ S, exchange Y w ((colDot v S)^2,perp v S) ∂gaussian m) =
      ∫ d, ∫ x, exchange Y w (D (x,d)) ∂μ ∂ν := by
    rw [← integral_prod_symm _ hi]
    change _ = ∫ z, exchange Y w (D z) ∂(gaussianReal (colDot v m) 1).prod
      ((gaussian m).map (perp v))
    rw [← projected_pair_law v m hv,integral_map_of_stronglyMeasurable hm
      (show StronglyMeasurable (fun z => exchange Y w (D z)) from
        ((exchange_meas hY w).comp hd).stronglyMeasurable)]
  have ht : |colDot v m| ≤ |a| := by
    apply sq_le_sq.mp
    rw [← ha]
    exact sub_nonneg.mp (perp_mem v m hv).1
  rw [he,← smul_eq_mul,← integral_indicator_const _ measurableSet_Icc]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono hi.integral_prod_right.abs ((integrable_const _).indicator measurableSet_Icc)
  intro d
  by_cases hd' : d ∈ Icc (1:ℝ) 2
  · simpa only [exchange,D,hd',ite_true,indicator_of_mem,μ] using
      shift_cost ht hc (h d hd')
  · simp [exchange,D,hd']


/-- Appendix `sec:logproof`. Before averaging over T the two-strip
exchange costs at most a constant times the squared probability width. -/
theorem conditional_cost (v m : Fin (n+1) → ℝ) (hv : colSq v = 1) {a : ℝ}
    (ha : colSq m = a^2) (hc : 0 < c) (hY : Measurable Y)
    (h : ∀ d ∈ Icc (1:ℝ) 2, Strips c C K (Y d) w) :
    |∫ S, (if perp v S ∈ Icc (1:ℝ) 2 then delta (Y (perp v S)) w ((colDot v S)^2)
      else 0) ∂gaussian m| ≤
      2*K * w^2 * a^2 * exp (-a^2/2 + (2+2*√(2*C))*|a|) := by
  have hK := (h 1 ⟨le_rfl,by norm_num⟩).pos
  apply (projected_cost v m hv ha hc hY h).trans
  refine (mul_le_mul_of_nonneg_right (residual_prob v m hv) (by positivity)).trans_eq ?_
  rw [perp,ha,sqrt_sq_eq_abs]
  let z := colDot v m
  have e : -a^2/2 + (2+2*√(2*C))*|a| =
      (-(a^2-z^2)/2+2*|a|) + (-(z^2)/2) + 2*(|a| * √(2*C)) := by ring
  rw [e,exp_add (_ + -z^2/2),exp_add _ (-z^2/2)]
  unfold z
  ring


/-- Appendix `sec:logproof`. At zero first-column mean the absolute
change integrates to twice the exchanged mass times the residual probability. -/
theorem conditional_diff (v : Fin (n+1) → ℝ) (hv : colSq v = 1)
    (hY : Measurable Y) (h : ∀ d ∈ Icc (1:ℝ) 2, Strips c C K (Y d) w) :
    (∫ S, |if perp v S ∈ Icc (1:ℝ) 2 then delta (Y (perp v S)) w ((colDot v S)^2)
      else 0| ∂gaussian 0) = (chiSqLaw n).real (Icc 1 2) * (2*w) := by
  let p := fun S => ((colDot v S)^2,perp v S)
  have hm : Measurable p := by unfold p perp colDot colSq; fun_prop
  have hf : StronglyMeasurable (fun z => |exchange Y w z|) := by
    simp_rw [← Real.norm_eq_abs]
    exact (exchange_meas hY w).stronglyMeasurable.norm
  have hi : Integrable (fun z => |exchange Y w z|) ((chiSqLaw 1).prod (chiSqLaw n)) :=
    (exchange_int measurable_id hY w).abs
  change (∫ S, |exchange Y w (p S)| ∂gaussian 0) = _
  rw [← integral_map_of_stronglyMeasurable hm hf,show (gaussian 0).map p = _ from
    Switch.joint_squares v hv,integral_prod_symm _ hi,← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun d => ?_
  by_cases hd : d ∈ Icc (1:ℝ) 2
  · simpa only [exchange,hd,ite_true,indicator_of_mem] using (h d hd).disagreement
  · simp [exchange,hd]

end CLRT.Swap
