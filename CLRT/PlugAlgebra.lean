module

public import CLRT.PlugGram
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

theorem pd_open : IsOpen pd := by
  have h : Continuous det := by unfold det; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const h)

theorem domain_open : IsOpen domain :=
  pd_open.inter (pd_open.preimage (continuous_const.sub continuous_id))

theorem pd_measurable : MeasurableSet pd := pd_open.measurableSet

theorem domain_measurable : MeasurableSet domain := domain_open.measurableSet

theorem scatter_measurable (k : ℕ) : Measurable (scatter (k:=k)) := by
  unfold scatter colSq colDot; fun_prop

theorem bart_measurable : Measurable bart := by unfold bart; fun_prop

theorem factor_measurable : Measurable factor := by unfold factor det; fun_prop

theorem expand_measurable : Measurable (Function.uncurry expand) := by
  unfold Function.uncurry expand factor det transport; fun_prop

theorem project_measurable : Measurable (Function.uncurry project) := by
  unfold Function.uncurry project factor det transport; fun_prop

theorem gram_measurable (k m : ℕ) : Measurable (gram (k:=k) (m:=m)) :=
  project_measurable.comp (((scatter_measurable k).comp measurable_fst).prodMk
    (((scatter_measurable k).comp measurable_fst).add
      ((scatter_measurable m).comp measurable_snd)))

theorem factor_mem (hA : A ∈ pd) : factor A ∈ positive :=
  ⟨hA.1,div_pos hA.2 hA.1⟩

theorem bart_factor (hA : A ∈ pd) : bart (factor A) = A := by
  have hx : 0 < A.1 := hA.1
  have hx' := sqrt_pos.mpr hx
  simp only [bart,factor,det,Prod.ext_iff,div_pow,sq_sqrt hx.le]
  constructor
  · trivial
  constructor
  · field_simp
  · field_simp; ring

theorem det_bart (hR : R ∈ positive) : det (bart R) = R.1 * R.2.2 := by
  simp only [det,bart,mul_pow,sq_sqrt (le_of_lt hR.1)]
  ring

theorem bart_mem (hR : R ∈ positive) : bart R ∈ pd :=
  ⟨hR.1,(det_bart hR).symm ▸ mul_pos hR.1 hR.2⟩

theorem factor_bart (hR : R ∈ positive) : factor (bart R) = R := by
  have hx : 0 < R.1 := hR.1
  have hx' := sqrt_pos.mpr hx
  rw [factor,det_bart hR]
  simp [bart,hx.ne',hx'.ne']

theorem pd_add (hA : A ∈ pd) (hB : B ∈ pd) : A+B ∈ pd := by
  have ha : 0 < A.1 := hA.1
  have hb : 0 < B.1 := hB.1
  refine ⟨add_pos ha hb, pos_of_mul_pos_right ?_ (mul_pos ha hb).le⟩
  have hd : 0 < det A := hA.2
  have he : 0 < det B := hB.2
  rw [show A.1 * B.1 * det (A+B) =
    (A.1+B.1)*(B.1*det A + A.1*det B) + (A.1*B.2.1 - B.1*A.2.1)^2 by
      simp only [det,Prod.fst_add,Prod.snd_add]; ring]
  positivity

theorem transport_det (x z y : ℝ) (K : Mat) :
    det (transport x z y K) = (x*y)^2 * det K := by
  unfold det transport
  ring

theorem transport_sub (x z y : ℝ) (A B : Mat) :
    transport x z y (A-B) = transport x z y A - transport x z y B := by
  simp only [transport,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]
  constructor <;> [ring;constructor <;> ring]

theorem transport_comp (x z y a b c : ℝ) (K : Mat) :
    transport x z y (transport a b c K) = transport (a*x) (a*z+b*y) (c*y) K := by
  simp only [transport,Prod.ext_iff]
  constructor <;> [ring;constructor <;> ring]

theorem transport_id (K : Mat) : transport 1 0 1 K = K := by simp [transport]

theorem expand_Id2 (hS : S ∈ pd) : expand S Id2 = S := by
  have h := factor_mem hS
  conv => rhs; rw [← bart_factor hS]
  simp [expand,transport,Id2,bart,sq_sqrt (le_of_lt h.1),sq_sqrt (le_of_lt h.2)]

theorem det_expand (hS : S ∈ pd) (K : Mat) : det (expand S K) = det S * det K := by
  have h := factor_mem hS
  rw [expand,transport_det,mul_pow,sq_sqrt (le_of_lt h.1),sq_sqrt (le_of_lt h.2),
    ←det_bart h,bart_factor hS]

theorem det_sub_expand (hS : S ∈ pd) (K : Mat) :
    det (S - expand S K) = det S * det (Id2-K) := by
  rw [← det_expand hS,show expand S (Id2-K) = expand S Id2 - expand S K from
    transport_sub _ _ _ _ _,expand_Id2 hS]

theorem project_expand (hS : S ∈ pd) (K : Mat) : project (expand S K) S = K := by
  have h := factor_mem hS
  have hx := sqrt_pos.mpr h.1
  have hy := sqrt_pos.mpr h.2
  rw [expand,project,transport_comp,mul_inv_cancel₀ hx.ne',mul_inv_cancel₀ hy.ne']
  convert transport_id K using 2
  field_simp
  ring

theorem expand_project (hS : S ∈ pd) (A : Mat) : expand S (project A S) = A := by
  have h := factor_mem hS
  have hx := sqrt_pos.mpr h.1
  have hy := sqrt_pos.mpr h.2
  rw [expand,project,transport_comp,inv_mul_cancel₀ hx.ne',inv_mul_cancel₀ hy.ne']
  convert transport_id A using 2
  field_simp
  ring

theorem expand_pd (hS : S ∈ pd) (K : Mat) : expand S K ∈ pd ↔ K ∈ pd := by
  have hs : 0 < S.1 := hS.1
  have hd : 0 < det S := hS.2
  have hh : (expand S K).1 = S.1*K.1 := by simp [expand,transport,factor,sq_sqrt hs.le]
  simp only [pd,mem_ofPred_eq,hh,det_expand hS,mul_pos_iff_of_pos_left hs,mul_pos_iff_of_pos_left hd]

theorem expand_mem (hS : S ∈ pd) (K : Mat) :
    expand S K ∈ pd ∧ S-expand S K ∈ pd ↔ K ∈ domain := by
  have he : S-expand S K = expand S (Id2-K) := by
    rw [show expand S (Id2-K) = expand S Id2 - expand S K from
      transport_sub _ _ _ _ _,expand_Id2 hS]
  rw [he,expand_pd hS,expand_pd hS]; rfl

theorem project_mem (hA : A ∈ pd) (hB : B ∈ pd) : project A (A+B) ∈ domain := by
  have hS := pd_add hA hB
  rw [← expand_mem hS,expand_project hS,add_sub_cancel_left]
  exact ⟨hA,hB⟩

end CLRT.Plug
