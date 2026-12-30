module

public import CLRT.OracleAngularLimitDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
namespace CLRT.Oracle

variable {k : ℕ} {ι : Type*} {l : Filter ι} {b : ι → ℝ}

private theorem scaled_column (u t : Fin k → ℝ)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => (b i)⁻¹ • (b i • u + t)) l (𝓝 u) := by
  have hi : Tendsto (fun i => (b i)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv,Real.norm_eq_abs]
    exact tendsto_inv_atTop_zero.comp hb
  have h := (hi.smul (tendsto_const_nhds (x := t))).const_add u
  rw [zero_smul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  rw [smul_add,inv_smul_smul₀ (abs_pos.mp hi)]

/-- Appendix `sec:dirproof`. The reciprocal squared norm of the scaled
column converges to one even if the sign of b does not stabilize. -/
theorem length_ratio (u t : Fin k → ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => (b i)^2 / colSq (b i • u + t)) l (𝓝 1) := by
  have hc : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have h := (hc.tendsto _).comp (scaled_column u t hb)
  rw [hu] at h
  simpa only [Function.comp_def,colSq_smul,inv_pow,mul_inv,inv_inv,inv_one,div_eq_mul_inv]
    using h.inv₀ one_ne_zero

/-- Appendix `sec:dirproof`. For any fixed disturbance the observed
squared length diverges with the nuisance signal. -/
theorem length_top (u t : Fin k → ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => colSq (b i • u + t)) l atTop := by
  have hs : Tendsto (fun i => (b i)^2 / 4) l atTop := by
    simpa only [← sq,sq_abs] using (hb.atTop_mul_atTop₀ hb).atTop_div_const
      (by norm_num : (0:ℝ) < 4)
  refine tendsto_atTop_mono' l ?_ hs
  filter_upwards [hs.eventually (eventually_ge_atTop (colSq t)),
    hb.eventually (eventually_gt_atTop 0)] with i hi hi'
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 4)).mpr
    (length_good (b i) (abs_pos.mp hi') u t hu hi).2

/-- Appendix `sec:dirproof`. The observed and true lines coincide
in the limit, irrespective of orientation. -/
theorem cosLine_limit (u t : Fin k → ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => cosLine u (b i • u + t)) l (𝓝 1) := by
  have hq := length_top u t hu hb
  have h := (((hq.const_div_atTop (perp u t)).const_sub 1).sqrt)
  rw [sub_zero,Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [← cosLine_identity u t (b i) hu hi,mul_div_cancel_left₀ _ hi.ne',
    sub_sub_cancel,Real.sqrt_sq (by unfold cosLine; positivity)]

/-- Appendix `sec:dirproof`. The leading angular loss is one half of
the squared disturbance orthogonal to u. -/
theorem angle_limit (u t : Fin k → ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => (b i)^2 * (cosLine u (b i • u + t) - 1)) l
      (𝓝 (-(perp u t)/2)) := by
  have h := ((length_ratio u t hu hb).mul_const (-perp u t)).div
    ((cosLine_limit u t hu hb).add_const 1) (by norm_num)
  rw [one_mul,one_add_one_eq_two] at h
  refine h.congr' ?_
  filter_upwards [(length_top u t hu hb).eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < cosLine u (b i • u + t) + 1 := by unfold cosLine; positivity
  rw [Pi.div_apply,← cosLine_identity u t (b i) hu hi]
  field_simp
  ring

/-- Appendix `sec:dirproof`. Squared length left after projecting on
the line spanned by the second column. -/
theorem perp_lineUnit (T S : Fin k → ℝ) :
    perp (lineUnit T) S = colSq S - (colDot T S)^2 / colSq T := by
  have h : colDot (lineUnit T) S = (Real.sqrt (colSq T))⁻¹ * colDot T S := by
    simp only [colDot,lineUnit,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have ht : 0 ≤ colSq T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [perp,h,mul_pow,inv_pow,Real.sq_sqrt ht,div_eq_inv_mul]

/-- Appendix `sec:dirproof`. The residual formed using the estimated line
converges to the orthogonal component of the first-column noise. -/
theorem residual_limit (u t s : Fin k → ℝ) (a : ℝ) (hu : colSq u = 1)
    (hb : Tendsto (fun i => |b i|) l atTop) :
    Tendsto (fun i => perp (lineUnit (b i • u + t)) (a • u + s)) l (𝓝 (perp u s)) := by
  let S := a • u + s
  have hv := scaled_column u t hb
  have hc : Continuous (colSq (ι := Fin k)) := by unfold colSq; fun_prop
  have hz : Continuous (fun v => colDot v S) := by unfold colDot; fun_prop
  have h := ((((hz.tendsto _).comp hv).pow 2).div ((hc.tendsto _).comp hv)
    (by rw [hu]; exact one_ne_zero)).const_sub (colSq S)
  rw [hu,div_one,← perp,show perp u S = perp u s from perp_shift u s a hu] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hne := pow_ne_zero 2 (inv_ne_zero (abs_pos.mp hi))
  have hd : colDot ((b i)⁻¹ • (b i • u + t)) S = (b i)⁻¹ * colDot (b i • u + t) S := by
    simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Pi.div_apply]
  simp only [Function.comp_apply,hd,mul_pow,colSq_smul,mul_div_mul_left _ _ hne,perp_lineUnit]
  rfl

end CLRT.Oracle
