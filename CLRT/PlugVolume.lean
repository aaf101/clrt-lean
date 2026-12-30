module

public import CLRT.PlugAlgebra
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CLRT.Plug
open Real Conditional Estimated
variable {k m n : ℕ} {A B K R S : Mat} {x z y a b u v : ℝ}

open Matrix

def triple : (Fin 3 → ℝ) ≃ₗ[ℝ] Mat where
  toFun v := (v 0,v 1,v 2)
  invFun K := ![K.1,K.2.1,K.2.2]
  left_inv := by intro v; funext i; fin_cases i <;> rfl
  right_inv := by intro K; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem triple_volume (M : Matrix (Fin 3) (Fin 3) ℝ) (hm : M.det ≠ 0) :
    Measure.map (fun K => triple (M *ᵥ triple.symm K)) volume =
      ENNReal.ofReal |M.det⁻¹| • (volume : Measure Mat) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure Mat) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let f := triple.toLinearMap.comp ((M.mulVecLin).comp triple.symm.toLinearMap)
  have hd : LinearMap.det f = M.det := (LinearMap.det_conj (M.mulVecLin) triple).trans
    (Matrix.det_mulVecLin M)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show LinearMap.det f ≠ 0 from hd ▸ hm)
  rw [hd] at h
  exact h

theorem transport_volume (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    Measure.map (transport x z y) volume =
      ENNReal.ofReal ((x*y)^3)⁻¹ • (volume : Measure Mat) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![x^2,0,0;x*z,x*y,0;z^2,2*z*y,y^2]
  have hd : M.det = (x*y)^3 := by simp [M,Matrix.det_fin_three]; ring
  have hm : M.det ≠ 0 := hd.symm ▸ (by positivity : (x*y)^3 ≠ 0)
  have he : transport x z y = fun K => triple (M *ᵥ triple.symm K) := by
    funext K
    simp [triple,M,transport]
    constructor <;> [ring; constructor <;> ring]
  rw [he,triple_volume M hm,hd,abs_of_pos (by positivity)]

/-- `sec:pluglik`. The Jacobian of congruence by the Cholesky factor
of the total scatter, including the exact transformed domain. -/
theorem expand_volume (hS : S ∈ pd) :
    Measure.map (expand S) (volume.restrict domain) =
      (ENNReal.ofReal ((det S * √(det S))⁻¹)) • volume.restrict {A | A ∈ pd ∧ S-A ∈ pd} := by
  have hm : Measurable (expand S) :=
    expand_measurable.comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {A | A ∈ pd ∧ S-A ∈ pd} :=
    pd_measurable.inter (pd_measurable.preimage (measurable_const.sub measurable_id))
  have hpre : expand S ⁻¹' {A | A ∈ pd ∧ S-A ∈ pd} = domain := Set.ext (expand_mem hS)
  rw [← hpre,←Measure.restrict_map hm hs,←Measure.restrict_smul]
  have h := factor_mem hS
  have hd : (√(factor S).1 * √(factor S).2.2)^3 = det S * √(det S) := by
    rw [← Real.sqrt_mul (le_of_lt h.1),←det_bart h,bart_factor hS,pow_succ,
      Real.sq_sqrt (le_of_lt hS.2)]
  unfold expand
  rw [transport_volume (sqrt_pos.mpr h.1) (sqrt_pos.mpr h.2),hd]

end CLRT.Plug
