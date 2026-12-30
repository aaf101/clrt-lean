module

public import CLRT.PlugAlgebra
public import CLRT.PlugRawDefs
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

theorem quad_scatter (p : Columns k) (u v : ℝ) :
    quad (scatter p) u v = colSq (fitColumn p.1 p.2 u v) := by
  rw [fitColumn_sq,quad,scatter]
  ring

theorem quad_nonneg (p : Columns k) (u v : ℝ) : 0 ≤ quad (scatter p) u v := by
  rw [quad_scatter]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pd_quad (hA : A ∈ pd) (hne : u ≠ 0 ∨ v ≠ 0) : 0 < quad A u v := by
  have hx : 0 < A.1 := hA.1
  have hd : 0 < det A := hA.2
  by_cases hv : v = 0
  · have hu := hne.resolve_right (not_not.mpr hv)
    simpa [quad,hv] using mul_pos hx (sq_pos_of_ne_zero hu)
  apply pos_of_mul_pos_right _ hx.le
  rw [show A.1 * quad A u v = (A.1*u+A.2.1*v)^2 + det A*v^2 by unfold det quad; ring]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hv))

theorem total_pd (p : Columns k) (hB : B ∈ pd) : scatter p + B ∈ pd := by
  let S := scatter p + B
  have hs : 0 < S.1 := add_pos_of_nonneg_of_pos
    (show 0 ≤ colSq p.1 from Finset.sum_nonneg fun _ _ => sq_nonneg _) hB.1
  refine ⟨hs,?_⟩
  have hq : 0 < quad S (-S.2.1) S.1 := by
    have he (u v : ℝ) : quad S u v = quad (scatter p) u v + quad B u v := by
      simp only [S,quad,Prod.fst_add,Prod.snd_add]; ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (quad_nonneg _ _ _) (pd_quad hB (Or.inr hs.ne'))
  have hd : quad S (-S.2.1) S.1 = S.1 * det S := by unfold quad det; ring
  rw [hd] at hq
  exact pos_of_mul_pos_right hq hs.le

theorem upper_scatter (x z y : ℝ) (p : Columns k) :
    scatter (upper x z y p) = transport x z y (scatter p) := by
  have he : z • p.1 + y • p.2 = fitColumn p.1 p.2 z y := by rfl
  simp only [scatter,upper,transport,he,colSq_smul,fitColumn_sq,Prod.ext_iff,eq_self,
    and_true,true_and]
  simp only [fitColumn,colDot,colSq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transport_add (x z y : ℝ) (A B : Mat) :
    transport x z y (A+B) = transport x z y A + transport x z y B := by
  simp only [transport,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  constructor <;> [ring;constructor <;> ring]

theorem transport_pd (hS : S ∈ pd) (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    transport x z y S ∈ pd := by
  refine ⟨mul_pos (sq_pos_of_pos hx) hS.1,?_⟩
  rw [transport_det]
  exact mul_pos (sq_pos_of_pos (mul_pos hx hy)) hS.2

theorem expand_transport (hx : 0 < x) (hy : 0 < y) (z : ℝ) (K : Mat) :
    expand (transport x z y Id2) K = transport x z y K := by
  have hR : (x^2,z,y^2) ∈ positive := ⟨sq_pos_of_pos hx,sq_pos_of_pos hy⟩
  have he : transport x z y Id2 = bart (x^2,z,y^2) := by
    simp [transport,bart,Id2,sqrt_sq hx.le]
  simp only [he,expand,factor_bart hR,sqrt_sq hx.le,sqrt_sq hy.le]

theorem expand_action (hS : S ∈ pd) (hx : 0 < x) (hy : 0 < y) (z : ℝ) (K : Mat) :
    expand (transport x z y S) K = transport x z y (expand S K) := by
  have h := factor_mem hS
  conv => lhs; rw [←expand_Id2 hS]
  unfold expand
  rw [transport_comp,transport_comp]
  exact expand_transport (mul_pos (sqrt_pos.mpr h.1) hx)
    (mul_pos (sqrt_pos.mpr h.2) hy) _ K

theorem project_action (hS : S ∈ pd) (hx : 0 < x) (hy : 0 < y) (z : ℝ) (A : Mat) :
    project (transport x z y A) (transport x z y S) = project A S := by
  have h := project_expand (transport_pd hS hx hy z) (project A S)
  rwa [expand_action hS hx hy,expand_project hS] at h

theorem gram_action (hx : 0 < x) (hy : 0 < y) (z : ℝ) (p : Columns k × Columns m)
    (hp : scatter p.2 ∈ pd) : gram (action x z y p) = gram p := by
  simp only [gram,action,upper_scatter,←transport_add]
  exact project_action (total_pd _ hp) hx hy z _

end CLRT.Plug
