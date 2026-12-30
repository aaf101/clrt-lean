module

public import CLRT.CriticalZeroDefs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.ABC
open AngularMixture FirstOrder

variable {n k : ℕ} {C : Coordinates} {α x : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
  {ψ : Test (Columns (n+2))}

private theorem test_abs (ψ φ : Test (Columns k)) (p : Columns k) :
    |ψ.reject p-φ.reject p| ≤ 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using reject_norm ψ φ p

private theorem colDot_sq (v w : Fin k → ℝ) : colDot v w ^ 2 ≤ colSq v * colSq w :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private theorem edge_integral (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ) :
    edgeGain ψ (clrtLevel n hα).1 V =
      ∫ p, (ψ.reject p - (clrtLevel n hα).1.reject p) *
        Real.exp (-Q V + colDot V p.2) * ((colDot V p.1)^2/2) ∂columnsLaw 0 0 := by
  let φ := (clrtLevel n hα).1
  let f := fun p => (ψ.reject p - φ.reject p) * (colDot V p.1)^2
  have hm : Measurable f := by
    unfold f colDot
    have hm := ψ.measurable
    have hm' := φ.measurable
    fun_prop
  have hb (p : Columns (n+2)) : ‖f p‖ ≤ colSq V * colSq p.1 := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
    exact (mul_le_of_le_one_left (sq_nonneg _) (test_abs ψ φ p)).trans (colDot_sq V p.1)
  have hi : Integrable f (columnsLaw 0 V) :=
    (((Oracle.colSq_integrable _).const_mul (colSq V)).comp_fst _).mono'
      hm.aestronglyMeasurable (ae_of_all _ hb)
  have hit : Integrable (fun p => f p * Real.exp (colDot V p.2)) (columnsLaw 0 0) := by
    refine (((Oracle.colSq_integrable _).const_mul (colSq V)).mul_prod
      (integrable_exp_dot V)).mono' (by unfold colDot; fun_prop) (ae_of_all _ fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hb p) (Real.exp_pos _).le
  have ht : (∫ p, f p ∂columnsLaw 0 V) = Real.exp (-Q V) *
      ∫ p, f p * Real.exp (colDot V p.2) ∂columnsLaw 0 0 := by
    rw [columnsLaw,columnsLaw,integral_prod _ hi,integral_prod _ hit,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun S => ?_)
    simpa only [Q,neg_div,Function.comp_apply,id_eq] using
      column_tilt V (hm.comp ((measurable_const (a := S)).prodMk measurable_id))
  have h0 : (∫ p, (ψ.reject p - φ.reject p) * colSq V ∂columnsLaw 0 V) = 0 := by
    rw [integral_mul_const,integral_sub (ψ.integrable _) (φ.integrable _)]
    change Rates.gain _ ψ φ * _ = 0
    rw [Rates.feasible_null hf,zero_mul]
  have hid := ((ψ.integrable (columnsLaw 0 V)).sub (φ.integrable _)).mul_const (colSq V)
  unfold edgeGain
  simp_rw [mul_sub]
  erw [integral_sub hi hid,h0,sub_zero,ht,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [f,φ,Real.exp_add]
  ring

private def edgeKernel (V : Fin k → ℝ) (x : ℝ) (p : Columns k) :=
  Real.exp (-Q V + Real.sqrt (1-x) * colDot V p.2) *
    ((Real.cosh (Real.sqrt x * colDot V p.1)-1)/x)

private theorem edge_kernel_limit (V : Fin k → ℝ) (p : Columns k) :
    Tendsto (fun x => edgeKernel V x p) (𝓝[>] 0)
      (𝓝 (Real.exp (-Q V + colDot V p.2) * ((colDot V p.1)^2/2))) := by
  have he : Tendsto (fun x => Real.exp (-Q V + Real.sqrt (1-x) * colDot V p.2))
      (𝓝[>] 0) (𝓝 (Real.exp (-Q V + colDot V p.2))) := by
    have h : Continuous (fun x => Real.exp (-Q V + Real.sqrt (1-x) * colDot V p.2)) := by
      fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine he.mul (cosh_zero_quot ?_ ?_)
  · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.sqrt.mul_const (colDot V p.1)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    rw [mul_pow,Real.sq_sqrt hp.le,mul_div_cancel_left₀ _ hp.ne']

private theorem root_dot_le (V S : Fin k → ℝ) (hx : x ≤ 1) :
    |Real.sqrt x * colDot V S| ≤ colSq V + colSq S/4 := by
  have h : |colDot V S| ≤ colSq V + colSq S/4 := by
    have hh : (colDot V S)^2 ≤ (colSq V + colSq S/4)^2 :=
      (colDot_sq V S).trans (by nlinarith [sq_nonneg (colSq V - colSq S/4)])
    exact abs_le.mpr (abs_le_of_sq_le_sq' hh (by unfold colSq; positivity))
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hx)).trans h

private theorem L_bound (V : Fin k → ℝ) (hx : x ∈ Icc (0:ℝ) 1) (p : Columns k) :
    L V x p ≤ Real.exp (2 * colSq V) * Real.exp ((1/2)*(colSq p.1+colSq p.2)/2) := by
  have hh (a : ℝ) : Real.cosh a ≤ Real.exp |a| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self a),Real.exp_le_exp.mpr (neg_le_abs a)]
  refine (mul_le_mul_of_nonneg_left (hh _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith [Q_nonneg V,root_dot_le V p.1 hx.2,(le_abs_self _).trans
      (root_dot_le V p.2 (sub_le_self 1 hx.1))])

private theorem quotient_formula (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    signedGain ψ (clrtLevel n hα).1 V x / x =
      ∫ p, (ψ.reject p - (clrtLevel n hα).1.reject p) * edgeKernel V x p ∂columnsLaw 0 0 := by
  let W := Real.sqrt (1-x) • V
  let φ := (clrtLevel n hα).1
  have hz := (signedGain_eq ψ φ W (left_mem_Icc.mpr zero_le_one)).symm.trans (signedGain_zero hf W)
  let a := Real.exp (-(x * Q V))
  rw [signedGain_eq _ _ _ hx, ← sub_zero (∫ p, _ ∂columnsLaw 0 0),
      ← mul_zero a,← hz, ← integral_const_mul]
  erw [← integral_sub (signedGain_integrable ψ φ V x) ((signedGain_integrable ψ φ W 0).const_mul a),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hd : colDot W p.2 = Real.sqrt (1-x) * colDot V p.2 := by
    simp only [W,colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have he : a * L W 0 p = Real.exp (-Q V + Real.sqrt (1-x) * colDot V p.2) := by
    simp only [a,L,hd,Q,W,colSq_smul,Real.sq_sqrt (sub_nonneg.mpr hx.2),sub_zero,Real.sqrt_one,
      one_mul,Real.sqrt_zero,zero_mul,Real.cosh_zero,mul_one,← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [mul_left_comm a,he]
  simp only [edgeKernel,L,φ]
  ring

private theorem edge_dom (ψ φ : Test (Columns k)) (V : Fin k → ℝ)
    (hx : x ∈ Ioc (0:ℝ) 1) (p : Columns k) :
    ‖(ψ.reject p-φ.reject p) * edgeKernel V x p‖ ≤
      (colSq V/2 * Real.exp (2*colSq V)) *
        ((1+colSq p.1+colSq p.2)^1 * Real.exp ((1/2)*(colSq p.1+colSq p.2)/2)) := by
  have h0 := hx.1
  have hd : 0 ≤ edgeKernel V x p := mul_nonneg (Real.exp_pos _).le
    (div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) h0.le)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
  refine (mul_le_of_le_one_left hd (test_abs ψ φ p)).trans ?_
  have hm : edgeKernel V x p ≤ (colDot V p.1)^2/2 * L V x p := by
    unfold edgeKernel L
    rw [mul_left_comm ((colDot V p.1)^2/2)]
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (cosh_upper_sq _) h0.le).trans_eq ?_) (Real.exp_pos _).le
    rw [mul_pow,Real.sq_sqrt h0.le]
    field_simp
  have hv : 0 ≤ colSq V := by unfold colSq; positivity
  have h₁ : (colDot V p.1)^2/2 ≤ colSq V/2 * (1+colSq p.1+colSq p.2)^1 := by
    have h₂ : 0 ≤ colSq p.2 := by unfold colSq; positivity
    nlinarith [colDot_sq V p.1,mul_nonneg hv h₂]
  exact hm.trans ((mul_le_mul h₁ (L_bound V ⟨h0.le,hx.2⟩ p) (L_pos _ _ _).le
    (by unfold colSq; positivity)).trans_eq (by ring))

/-- At zero angle, conditional similarity removes the change in the
second-column law. The surviving term is the quadratic gain in `sec:rapid`. -/
theorem edgeGain_limit (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ) :
    Tendsto (fun x : ℝ => signedGain ψ (clrtLevel n hα).1 V x / x) (𝓝[>] 0)
      (𝓝 (edgeGain ψ (clrtLevel n hα).1 V)) := by
  let φ := (clrtLevel n hα).1
  rw [edge_integral hf]
  let F (x : ℝ) (p : Columns (n+2)) := (ψ.reject p - φ.reject p) * edgeKernel V x p
  have hi := (poly_exp_cols_integrable (k := n+2) (by norm_num : (1/2:ℝ) < 1) 1).const_mul
    (colSq V/2 * Real.exp (2*colSq V))
  refine Tendsto.congr' (f₁ := fun x => ∫ p, F x p ∂columnsLaw 0 0) ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact (quotient_formula hf V ⟨hx.1.le,hx.2⟩).symm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi (ae_of_all _ fun p => ?_)
  · refine Eventually.of_forall fun x => ?_
    have hm := ψ.measurable
    have hφ := φ.measurable
    unfold F edgeKernel colDot
    fun_prop
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact ae_of_all _ (edge_dom ψ φ V hx)
  · simpa only [F,φ,mul_assoc] using
      (edge_kernel_limit V p).const_mul (ψ.reject p - φ.reject p)

theorem edgeGain_mem (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ) :
    edgeGain ψ (clrtLevel n hα).1 V ∈ Icc 0 (Q V) := by
  refine isClosed_Icc.mem_of_tendsto (edgeGain_limit hf V) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  exact ⟨div_nonneg (signedGain_nonneg hf V x) hx.1.le,
    (div_le_iff₀' hx.1).mpr ((signedGain_le hf V ⟨hx.1.le,hx.2⟩).trans (min_le_left _ _))⟩

/-- Error in the one-term expansion in `eq:tiny-angle`. At larger angles
the crude bound by Q suffices, giving the same final estimate. -/
theorem edgeGain_error (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    (hx : 0 < x) (hu : 128*(1+Q V)*x ≤ 1) :
    |signedGain ψ (clrtLevel n hα).1 V x / x - edgeGain ψ (clrtLevel n hα).1 V| ≤
      (2*angleError 1) * x * (1+Q V)^2 := by
  let φ := (clrtLevel n hα).1
  obtain ⟨a,ha⟩ := signedGain_approx ψ φ V (signedGain_zero hf V) 1 hx hu
  simp only [anglePoly,Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one,pow_one] at ha
  have he := ((edgeGain_limit hf V).ofReal.sub_const (a 0)).norm
  have hl := le_of_tendsto he (show ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖((signedGain ψ φ V t / t:ℝ):ℂ) - a 0‖ ≤ angleError 1 * ((1+Q V)^(1+1) * x) by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < 2*x by positivity)] with t ht
    exact ha t ht)
  have hi := ha x ⟨hx,by linarith⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a 0) _).trans ?_
  rw [norm_sub_rev (a 0)]
  exact (add_le_add hi hl).trans_eq (by ring)

theorem edgeGain_measurable (hf : Rates.feasible C n hα ψ) :
    Measurable (edgeGain ψ (clrtLevel n hα).1) := by
  rw [show edgeGain ψ (clrtLevel n hα).1 = _ from funext (edge_integral hf)]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hm := ψ.measurable
  have hg := (clrtLevel n hα).1.measurable
  unfold Q colDot colSq
  fun_prop


theorem edgeGain_error_all (hf : Rates.feasible C n hα ψ) (V : Fin (n+2) → ℝ)
    (hx : x ∈ Ioc (0:ℝ) 1) :
    |signedGain ψ (clrtLevel n hα).1 V x / x - edgeGain ψ (clrtLevel n hα).1 V| ≤
      (2*angleError 1) * x * (1+Q V)^2 := by
  by_cases hu : 128*(1+Q V)*x ≤ 1
  · exact edgeGain_error hf V hx.1 hu
  have hq := Q_nonneg V
  have hm := edgeGain_mem hf V
  have hg : signedGain ψ (clrtLevel n hα).1 V x / x ∈ Icc 0 (Q V) :=
    ⟨div_nonneg (signedGain_nonneg hf V x) hx.1.le,
      (div_le_iff₀' hx.1).mpr ((signedGain_le hf V ⟨hx.1.le,hx.2⟩).trans (min_le_left _ _))⟩
  have he : 128 ≤ 2*angleError 1 := by
    norm_num [angleError]
    linarith [Real.add_one_le_exp 1]
  refine le_trans (b := Q V) (abs_le.mpr (by
    constructor <;> linarith [hm.1,hm.2,hg.1,hg.2])) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hx.1.le) (sq_nonneg (1+Q V)))
  linarith [mul_le_mul_of_nonneg_right (not_le.mp hu).le (show 0 ≤ 1+Q V by positivity)]

end CLRT.ABC
