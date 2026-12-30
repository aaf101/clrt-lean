module

public import CLRT.PlugRawSubmodel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Matrix
open scoped MatrixOrder
namespace CLRT.PlugRaw
open Conditional (gaussian)
variable {n k m N : ℕ} {a b x z y β₀ γ : ℝ}


theorem split_sq (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m)) (X : Fin (1+m) → ℝ) :
    colSq X = ((Raw.splitColumn H X).1 0)^2 + colSq (Raw.splitColumn H X).2 := by
  have hs : colSq (rotate H X) = colSq X := by
    simpa [colSq, sq, colDot] using rotate_dot H X X
  rw [← hs]
  simp [colSq,Fin.sum_univ_add,Raw.splitColumn_apply,Raw.split_apply]

theorem split_dot (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m)) (u : Fin (1+m) → ℝ)
    (hu : rotate H u = Fin.append (fun _ : Fin 1 => (1:ℝ)) 0) (X : Fin (1+m) → ℝ) :
    colDot u X = (Raw.splitColumn H X).1 0 := by
  rw [← rotate_dot H,hu]
  simp [colDot,Fin.sum_univ_add,Raw.splitColumn_apply,Raw.split_apply,
    Fin.append_left,Fin.append_right]

theorem one_axis (Z : Matrix (Fin (1+m)) (Fin 1) ℝ) (hz : Function.Injective Z.mulVec)
    (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m))
    (hH : ∀ v, rotate H (Z.mulVec v) = Fin.append (Raw.designEquiv Z hz v) 0) :
    ∃ v : Fin 1 → ℝ, colSq (Z.mulVec v) = 1 ∧
      rotate H (Z.mulVec v) = Fin.append (fun _ : Fin 1 => (1:ℝ)) 0 := by
  let v := (Raw.designEquiv Z hz).symm (fun _ => 1)
  have hu : rotate H (Z.mulVec v) = Fin.append (fun _ : Fin 1 => (1:ℝ)) 0 := by
    rw [hH]
    simp [v]
  refine ⟨v,?_,hu⟩
  rw [split_sq H,Raw.splitColumn_apply,hu,Raw.split_append]
  simp [colSq]

theorem scalar_ratio {d r : ℝ} (hr : 0 < r) (hd : 0 < d) (x z : ℝ) :
    z^2 < ((√(d/r))⁻¹*x)^2 ↔
    √(z^2 / (r + z^2)) * √(x^2 + d) < |x| := by
  rw [← sq_lt_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (abs_nonneg x),
    mul_pow,mul_pow,inv_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity),sq_abs]
  field_simp
  constructor <;> intro h <;> linarith

theorem base_one (hγ : γ ∈ Ioo (0:ℝ) 1) (p : Columns 1 × Columns m) :
    (baseRule 0 m hγ).reject p =
      if zStar hγ ^ 2 < ((√(colSq p.2.1 / m))⁻¹ * p.1.1 0)^2 then 1 else 0 := by
  simp only [baseRule,levelRule,PlugSize.plugin,clrt_reject]
  simp [colSq,colDot,lr_one_instrument,PlugSize.firstSD]

/-- The estimated-covariance rule for one instrument is the angle rule
on the first centered column, almost surely under the central law. -/
theorem rawRatio (β₀ : ℝ) (H : Vec (1+m) ≃ₗᵢ[ℝ] Vec (1+m)) (u : Fin (1+m) → ℝ)
    (hu : rotate H u = Fin.append (fun _ : Fin 1 => (1:ℝ)) 0)
    (hm : 0 < m) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    (onCenter β₀ (rawRule (n := 0) (m := m) β₀ H hγ)).reject =ᵐ[columnsLaw 0 0]
      (PlugOne.ratio u (PlugOne.angleCut m hγ)).reject := by
  have he : ∀ᵐ X ∂gaussian (0 : Fin (1+m) → ℝ), 0 < colSq (Raw.splitColumn H X).2 :=
    (Raw.splitColumn_gaussian H 0).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae
        ((Conditional.gaussian_ac _ 0).ae_le (norm_positive_ae (⟨0,hm⟩ : Fin m))))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  simp only [onCenter,Function.comp_apply,rawRule,lift,adapt,MeasurableEquiv.trans_apply,
    MeasurableEquiv.apply_symm_apply,base_one,Raw.blocks_apply,PlugOne.ratio,PlugOne.angleCut]
  simp only [scalar_ratio (Nat.cast_pos.mpr hm) hp,split_sq H p.1,split_dot H u hu]

end CLRT.PlugRaw

