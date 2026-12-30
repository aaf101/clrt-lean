module

public import CLRT.CriticalZeroEdge
public import CLRT.CriticalZeroLimit
public import CLRT.ABCGain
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

variable {t : ℝ}

theorem edgeGain_integrable (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (fun V => edgeGain ψ (clrtLevel n hα).1 V * weight t V) := by
  obtain ⟨F,hF,hu⟩ := weight_Q_integrable (n+2)
    (show t ∈ Ioo (t/2) (1:ℝ) from ⟨half_lt_self ht.1,ht.2⟩) (half_pos ht.1)
  have hm := edgeGain_measurable hf
  refine hF.mono' (by unfold weight Q colSq; fun_prop) (ae_of_all _ fun V => ?_)
  obtain ⟨h₁,h₂⟩ := edgeGain_mem hf V
  have hw := weight_pos ht.1 V
  rw [Real.norm_of_nonneg (mul_nonneg h₁ hw.le)]
  exact (mul_le_mul_of_nonneg_right h₂ hw.le).trans
    (by simpa only [sub_zero] using hu 0 ⟨le_rfl,(half_pos ht.1).le⟩ V)

private theorem edgeGain_dct (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun x => ∫ V, signedGain ψ (clrtLevel n hα).1 V x / x * weight t V)
      (𝓝[>] 0) (𝓝 (∫ V, edgeGain ψ (clrtLevel n hα).1 V * weight t V)) := by
  obtain ⟨F,hF,hu⟩ := weight_Q_integrable (n+2)
    (show t ∈ Ioo (t/2) (1:ℝ) from ⟨half_lt_self ht.1,ht.2⟩) (half_pos ht.1)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hF (ae_of_all _ fun V =>
    (edgeGain_limit hf V).mul_const (weight t V))
  · refine Eventually.of_forall fun x => ?_
    have hm := (signedGain_continuous ψ (clrtLevel n hα).1).measurable.comp
      (measurable_id.prodMk (measurable_const (a := x)))
    unfold weight Q colSq
    exact ((hm.div_const _).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    refine ae_of_all _ fun V => ?_
    have h₁ := div_nonneg (signedGain_nonneg hf V x) hx.1.le
    have h₂ := (div_le_iff₀' hx.1).mpr
      ((signedGain_le hf V ⟨hx.1.le,hx.2⟩).trans (min_le_left _ _))
    have hw := weight_pos ht.1 V
    erw [Real.norm_of_nonneg (mul_nonneg h₁ hw.le)]
    exact (mul_le_mul_of_nonneg_right h₂ hw.le).trans
      (by simpa only [sub_zero] using hu 0 ⟨le_rfl,(half_pos ht.1).le⟩ V)


private def dq (ψ φ : Test (Columns k)) (t : ℝ) (y d : Columns k → ℝ)
    (x : ℝ) (p : Columns k) :=
  (ψ.reject p-φ.reject p) * ((realJ t (colSq p.2) (y p) (d p) x -
    Real.exp (t*colSq p.2/2))/x)

private theorem signed_quotient (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioc (0:ℝ) 1) :
    (∫ V, signedGain ψ (clrtLevel n hα).1 V x / x * weight t V) =
      (∫ p, dq ψ (clrtLevel n hα).1 t yStat dStat x p ∂columnsLaw 0 0) -
      ∫ p, dq ψ (clrtLevel n hα).1 t (yRef n α) (fun _ => 0) x p ∂columnsLaw 0 0 := by
  let φ := (clrtLevel n hα).1
  have hxi := Ioc_subset_Icc_self hx
  have hu := mixture_J_integrable ψ φ ht hxi
  have hv := reference_integrable n hα ψ φ
    (show (t:ℂ).re ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩) hxi
  have hm := mixture_identity ψ φ ht hxi
  have hz := reference_zero hf (t:ℂ) x
  apply Complex.ofReal_injective
  erw [← integral_sub ((stats_data n hα).quotient_integrable ht ψ φ hx)
    ((stats_ref n hα).quotient_integrable ht ψ φ hx)]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, Complex.ofReal_div,hm]
  have hr : (∫ p, (↑(ψ.reject p-φ.reject p):ℂ) *
      J t (colSq p.2) (knownCritical n α (colSq p.2)) 0 x ∂columnsLaw 0 0) = 0 := hz
  rw [← sub_zero (∫ p, _ ∂columnsLaw 0 0), ← hr, ← integral_sub hu hv, ← integral_div,
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [φ,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,realJ_ofReal,yRef]
  ring

private def dataDerivative (ψ φ : Test (Columns k)) (t : ℝ)
    (y d : Columns k → ℝ) (p : Columns k) :=
  (ψ.reject p - φ.reject p) * edgeJ t (colSq p.2) (y p) (d p)

private theorem derivative_identity (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ V, edgeGain ψ (clrtLevel n hα).1 V * weight t V) =
      (∫ p, dataDerivative ψ (clrtLevel n hα).1 t yStat dStat p ∂columnsLaw 0 0) -
      ∫ p, dataDerivative ψ (clrtLevel n hα).1 t (yRef n α) (fun _ => 0) p ∂columnsLaw 0 0 := by
  let φ := (clrtLevel n hα).1
  have h := ((stats_data n hα).quotient_limit ht ψ φ).sub
    ((stats_ref n hα).quotient_limit ht ψ φ)
  refine tendsto_nhds_unique ((edgeGain_dct hf ht).congr' ?_) h
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  exact signed_quotient hf ht hx

private theorem edge_loss (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (t : ℝ) :
    edgeLoss n hα ψ t =
      dataDerivative ψ (clrtLevel n hα).1 t (yBound n α) dStat -
      dataDerivative ψ (clrtLevel n hα).1 t yStat dStat := by
  funext p
  have hs : 0 ≤ (ψ.reject p-(clrtLevel n hα).1.reject p) * (yBound n α p-yStat p) := by
    rw [← neg_sub (yStat p),mul_neg,neg_nonneg]
    exact data_sign n hα ψ p
  rw [edgeLoss,mul_assoc _, ← abs_mul,abs_of_nonneg hs]
  simp only [Pi.sub_apply,dataDerivative,edgeJ]
  ring

private theorem edge_boundary (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (t : ℝ) :
    edgeBoundary n hα ψ t =
      dataDerivative ψ (clrtLevel n hα).1 t (yBound n α) dStat -
      dataDerivative ψ (clrtLevel n hα).1 t (yRef n α) (fun _ => 0) := by
  funext p
  simp only [edgeBoundary,Pi.sub_apply,dataDerivative,edgeJ]
  ring

theorem edgeLoss_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (edgeLoss n hα ψ t) (columnsLaw 0 0) := by
  rw [edge_loss]
  exact ((stats_bound n hα).edgeJ_integrable ht ψ _).sub
    ((stats_data n hα).edgeJ_integrable ht ψ _)

theorem edgeBoundary_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (edgeBoundary n hα ψ t) (columnsLaw 0 0) := by
  rw [edge_boundary]
  exact ((stats_bound n hα).edgeJ_integrable ht ψ _).sub
    ((stats_ref n hα).edgeJ_integrable ht ψ _)

/-- The zero-angle version of `eq:ABC`. The integral of the directional
quadratic gain and the nonnegative boundary loss add to the signed
boundary-to-reference term for every subcritical scale. -/
theorem edge_identity (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ V, edgeGain ψ (clrtLevel n hα).1 V * weight t V) +
      (∫ p, edgeLoss n hα ψ t p ∂columnsLaw 0 0) =
      ∫ p, edgeBoundary n hα ψ t p ∂columnsLaw 0 0 := by
  let φ := (clrtLevel n hα).1
  have hb := (stats_bound n hα).edgeJ_integrable ht ψ φ
  have hd := (stats_data n hα).edgeJ_integrable ht ψ φ
  have hr := (stats_ref n hα).edgeJ_integrable ht ψ φ
  rw [derivative_identity hf ht,edge_loss,edge_boundary]
  simp only [Pi.sub_apply,dataDerivative]
  rw [integral_sub hb hd,integral_sub hb hr]
  ring


theorem edgeLoss_nonneg (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (ht : 0 ≤ t) (p : Columns (n+2)) :
    0 ≤ edgeLoss n hα ψ t p := by
  unfold edgeLoss colSq
  positivity

theorem edgeBoundary_nonneg (hf : Rates.feasible C n hα ψ) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ ∫ p, edgeBoundary n hα ψ t p ∂columnsLaw 0 0 := by
  rw [← edge_identity hf ht]
  exact add_nonneg (integral_nonneg fun V => mul_nonneg (edgeGain_mem hf V).1 (weight_pos ht.1 V).le)
    (integral_nonneg (edgeLoss_nonneg n hα ψ ht.1.le))

end CLRT.ABC
