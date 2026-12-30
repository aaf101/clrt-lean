module
public import CLRT.FisherWeighted
public import CLRT.PolarGaussian
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import all CLRT.SwapGaussianTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! The intrinsic gradient for Lipschitz weights on the unit sphere (`eq:fisher`). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real WithLp
open scoped NNReal
namespace CLRT.Fisher.Energy
open Conditional (gaussian)
open Window NormedSpace
variable {k n : ℕ} {f : (Fin k → ℝ) → ℝ} {A : ℝ≥0}
  {α a b s : ℝ} {u v : Fin k → ℝ}

def Lip (f : (Fin k → ℝ) → ℝ) (A : ℝ≥0) :=
  LipschitzOnWith A (fun v : Vec k => f v.ofLp) {v | ‖v‖ = 1}

/-- Extension along rays. Its Euclidean derivative at a unit vector is the
intrinsic derivative on the sphere, with radial component zero. -/
def lift (f : (Fin k → ℝ) → ℝ) (v : Vec k) := f (normalize v).ofLp

def gradient (f : (Fin k → ℝ) → ℝ) (u : Fin k → ℝ) :=
  ‖fderiv ℝ (lift f) (toLp 2 u)‖

theorem vec_norm (u : Fin k → ℝ) : ‖(toLp 2 u : Vec k)‖ = √(colSq u) := by
  rw [← norm_sq_col,sqrt_sq (norm_nonneg _)]

theorem unit_vec (hu : colSq u = 1) : ‖(toLp 2 u : Vec k)‖ = 1 := by
  rw [vec_norm,hu,sqrt_one]

private theorem norm_diff {x y : Vec k} (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
  rw [← norm_smul_of_nonneg (norm_nonneg x),smul_sub,norm_smul_normalize]
  apply (norm_sub_le_norm_sub_add_norm_sub x y _).trans
  have he : y - ‖x‖ • normalize y = (‖y‖-‖x‖) • normalize y := by
    rw [sub_smul,norm_smul_normalize]
  rw [he,norm_smul,norm_normalize hy,mul_one,Real.norm_eq_abs,←abs_sub_comm]
  linarith [abs_norm_sub_norm_le x y]

theorem Lip.shell (h : Lip f A) {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith (A * 2 / r.toNNReal) (lift f) {x | r < ‖x‖} := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  have hx' : r < ‖x‖ := hx
  have hy' : r < ‖y‖ := hy
  have hn := norm_pos_iff.mp (hr.trans hx')
  have hm := norm_pos_iff.mp (hr.trans hy')
  apply (lipschitzOnWith_iff_norm_sub_le.mp h (x:=normalize x) (norm_normalize hn)
    (y:=normalize y) (norm_normalize hm)).trans
  rw [NNReal.coe_div,NNReal.coe_mul,Real.coe_toNNReal r hr.le,NNReal.coe_ofNat,
    div_mul_eq_mul_div,le_div_iff₀ hr]
  have hh := (mul_le_mul_of_nonneg_right hx'.le (norm_nonneg _)).trans (norm_diff (x:=x) hm)
  linarith only [mul_le_mul_of_nonneg_left hh A.coe_nonneg]

theorem gradient_meas (f : (Fin k → ℝ) → ℝ) : Measurable (gradient f) :=
  ((measurable_fderiv ℝ (lift f)).comp (WithLp.measurable_toLp _ _)).norm

theorem Lip.bound (h : Lip f A) (hu : colSq u = 1) : gradient f u ≤ 4*A := by
  have hn : {v : Vec k | (1:ℝ)/2 < ‖v‖} ∈ 𝓝 (toLp 2 u) :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (by
      change 1/2 < ‖(toLp 2 u : Vec k)‖
      rw [unit_vec hu]; norm_num)
  apply (norm_fderiv_le_of_lipschitzOn ℝ hn (h.shell (by norm_num))).trans
  rw [NNReal.coe_div,NNReal.coe_mul,Real.coe_toNNReal _ (by norm_num),NNReal.coe_ofNat]
  linarith

private theorem radial_ae (h : Lip f A) (μ : Measure (Vec k)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ≠ 0 → DifferentiableAt ℝ (lift f) x := by
  have he (i : ℕ) := (h.shell (show (0:ℝ)<1/((i:ℝ)+1) by positivity)).ae_differentiableWithinAt_of_mem
    (μ:=μ)
  filter_upwards [ae_all_iff.mpr he] with x hx hn
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
  exact (hx i hi).differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hi)

theorem to_direction (x : Fin k → ℝ) :
    (toLp 2 (direction x) : Vec k) = normalize (toLp 2 x) := by
  unfold NormedSpace.normalize direction
  rw [vec_norm]
  rfl

theorem Lip.differentiable (h : Lip f A) (j : Fin k) :
    ∀ᵐ u ∂directions k, DifferentiableAt ℝ (lift f) (toLp 2 u) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  have hm : Measurable e := e.continuous.measurable
  have : (volume.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have ha : gaussian (0:Fin k → ℝ) ≪ volume := by
    unfold gaussian
    rw [Swap.product_density _ (by norm_num)]
    exact withDensity_absolutelyContinuous _ _
  have he := ((ha.map hm).ae_le (radial_ae h (volume.map e)))
  rw [directions,ae_map_iff direction_measurable.aemeasurable
    (show MeasurableSet {x : Fin k → ℝ | DifferentiableAt ℝ (lift f) (toLp 2 x)}
      from (WithLp.measurable_toLp _ _) (measurableSet_of_differentiableAt ℝ (lift f)))]
  filter_upwards [ae_of_ae_map hm.aemeasurable he,norm_positive_ae j] with x hx hp
  have hpos : 0 < ‖e x‖ := by
    rw [show e x = toLp 2 x from rfl,vec_norm]; exact sqrt_pos.mpr hp
  have hd := hx (norm_pos_iff.mp hpos)
  rw [to_direction]
  change DifferentiableAt ℝ (lift f) (normalize (e x))
  let g := fun v : Vec k => ‖e x‖ • v
  have hg : DifferentiableAt ℝ g (normalize (e x)) :=
    by unfold g; fun_prop
  have hh : DifferentiableAt ℝ (lift f) (g (normalize (e x))) := by
    rw [show g (normalize (e x)) = e x from norm_smul_normalize _]
    exact hd
  have heq : lift f ∘ g = lift f := by
    ext v; simp [lift,g,normalize_smul_of_pos hpos]
  exact heq ▸ hh.comp _ hg

end CLRT.Fisher.Energy
