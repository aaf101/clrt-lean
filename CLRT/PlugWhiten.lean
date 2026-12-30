module

public import CLRT.PlugCongruence
public import CLRT.PlugSizeResidual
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

open PlugRaw

theorem residual_det (r : Columns m) (hr : scatter r ∈ pd) :
    colSq (PlugSize.resid r) = det (scatter r) / colSq r.1 := by
  have hx : 0 < colSq r.1 := hr.1
  have hd : colDot r.2 r.1 = colDot r.1 r.2 := by simp [colDot,mul_comm]
  rw [PlugSize.resid_sq r hx,projectionResidual,statistic]
  simp only [hd,scatter,det]
  field_simp

theorem sd_positive (hm : 0 < m) (r : Columns m) (hr : scatter r ∈ pd) :
    0 < PlugSize.firstSD r ∧ 0 < PlugSize.secondSD r := by
  have hx : 0 < colSq r.1 := hr.1
  have hd : 0 < det (scatter r) := hr.2
  rw [PlugSize.firstSD,PlugSize.secondSD,residual_det r hr]
  constructor <;> positivity

theorem residual_white (hm : 0 < m) (r : Columns m) (hr : scatter r ∈ pd) :
    scatter (upper (PlugSize.firstSD r)⁻¹ (-(PlugSize.coef r) / PlugSize.secondSD r)
      (PlugSize.secondSD r)⁻¹ r) = (m:ℝ) • Id2 := by
  have hx : 0 < colSq r.1 := hr.1
  have hd : 0 < colSq (PlugSize.resid r) :=
    (residual_det r hr).symm ▸ div_pos hr.2 hx
  have hs : PlugSize.secondSD r ^ 2 = colSq (PlugSize.resid r) / (m:ℝ) :=
    Real.sq_sqrt (div_pos hd (by positivity)).le
  have he : upper (PlugSize.firstSD r)⁻¹ (-(PlugSize.coef r) / PlugSize.secondSD r)
      (PlugSize.secondSD r)⁻¹ r =
      ((PlugSize.firstSD r)⁻¹ • r.1,(PlugSize.secondSD r)⁻¹ • PlugSize.resid r) := by
    rw [upper,PlugSize.resid,smul_sub,sub_eq_add_neg,←mul_smul,
      show -(PlugSize.coef r) / PlugSize.secondSD r = -((PlugSize.secondSD r)⁻¹ * PlugSize.coef r) by ring,neg_smul,add_comm]
  rw [he]
  simp only [scatter,Id2,colSq_smul,inv_pow,PlugSize.firstSD_sq,hs,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,Prod.ext_iff]
  refine ⟨by field_simp,?_,by field_simp⟩
  have ho : colDot r.1 (PlugSize.resid r) = 0 := by
    simp only [PlugSize.resid,colDot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib,show ∀ i, r.1 i*(PlugSize.coef r*r.1 i) =
        PlugSize.coef r*r.1 i^2 from fun i => by ring,←Finset.mul_sum]
    change colDot r.1 r.2 - (colDot r.1 r.2 / colSq r.1) * colSq r.1 = 0
    field_simp
    ring
  rw [show colDot ((PlugSize.firstSD r)⁻¹ • r.1) ((PlugSize.secondSD r)⁻¹ • PlugSize.resid r) =
      (PlugSize.firstSD r)⁻¹*(PlugSize.secondSD r)⁻¹*colDot r.1 (PlugSize.resid r) by
      simp only [colDot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring,ho,mul_zero]

theorem plugin_gram (hm : 0 < m) (p : Columns k × Columns m) (hr : scatter p.2 ∈ pd) :
    let A := scatter (PlugSize.plugin p)
    gram p = project A (A + (m:ℝ) • Id2) := by
  obtain ⟨hx,hy⟩ := sd_positive hm _ hr
  rw [← gram_action (inv_pos.mpr hx) (inv_pos.mpr hy) (-(PlugSize.coef p.2) / PlugSize.secondSD p.2) p hr]
  have hf : upper (PlugSize.firstSD p.2)⁻¹ (-(PlugSize.coef p.2) / PlugSize.secondSD p.2)
      (PlugSize.secondSD p.2)⁻¹ p.1 = PlugSize.plugin p := by
    rw [upper,PlugSize.plugin,smul_sub,sub_eq_add_neg,←mul_smul,
      show -(PlugSize.coef p.2) / PlugSize.secondSD p.2 =
        -((PlugSize.secondSD p.2)⁻¹ * PlugSize.coef p.2) by ring,neg_smul,add_comm]
  simp only [gram,action,hf,residual_white hm p.2 hr]

end CLRT.Plug
