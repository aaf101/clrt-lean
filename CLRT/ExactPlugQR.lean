module

public import CLRT.PlugLikelihood
public import CLRT.PlugRawCoord
public import CLRT.RotationAverage
import all CLRT.AnnulusOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thin QR decomposition and the Gram matrix in `sec:gram`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.Plug
open Real

variable {k n m : ℕ} {u : Fin k → ℝ}


open RotationAverage
open PlugRaw (upper)


def frame (p : Columns k) : Columns k :=
  let q := factor (scatter p)
  upper (√q.1)⁻¹ (-q.2.1/(√q.1*√q.2.2)) (√q.2.2)⁻¹ p


theorem frame_measurable (k : ℕ) : Measurable (frame (k:=k)) := by
  unfold frame upper scatter colSq colDot factor det
  fun_prop


theorem frame_unit {p : Columns k} (hp : scatter p ∈ pd) : scatter (frame p) = Id2 := by
  unfold frame
  dsimp only
  rw [upper_scatter]
  change project (scatter p) (scatter p) = Id2
  conv => lhs; arg 1; rw [← expand_Id2 hp]
  exact project_expand hp Id2


theorem frame_rebuild {p : Columns k} (hp : scatter p ∈ pd) :
    let q := factor (scatter p)
    upper (√q.1) q.2.1 (√q.2.2) (frame p) = p := by
  intro q
  have h₁ : 0 < √q.1 := sqrt_pos.mpr (factor_mem hp).1
  have h₂ : 0 < √q.2.2 := sqrt_pos.mpr (factor_mem hp).2
  change upper _ _ _ (upper (√q.1)⁻¹ (-q.2.1/(√q.1*√q.2.2)) (√q.2.2)⁻¹ p) = _
  simp only [upper,smul_smul,mul_inv_cancel₀ h₁.ne',one_smul,smul_add,
    mul_inv_cancel₀ h₂.ne',←add_assoc,← add_smul]
  rw [show q.2.1*(√q.1)⁻¹ + √q.2.2*(-q.2.1/(√q.1*√q.2.2)) = 0 by
    field_simp; ring,zero_smul,zero_add]


theorem frame_unique {p : Columns k} (hp : scatter p = Id2) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (z : ℝ) : frame (upper x z y p) = p := by
  have h : scatter (upper x z y p) = bart (x^2,z,y^2) := by
    rw [upper_scatter,hp]
    simp [transport,Id2,bart,sqrt_sq hx.le]
  have hm : (x^2,z,y^2) ∈ positive := ⟨sq_pos_of_pos hx,sq_pos_of_pos hy⟩
  simp only [frame,h,factor_bart hm,sqrt_sq hx.le,sqrt_sq hy.le]
  exact PlugRaw.upper_inv hx.ne' hy.ne' z p


theorem frame_action {p : Columns k} (hp : scatter p ∈ pd) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (z : ℝ) : frame (upper x z y p) = frame p := by
  let q := factor (scatter p)
  have h₁ : 0 < √q.1 := sqrt_pos.mpr (factor_mem hp).1
  have h₂ : 0 < √q.2.2 := sqrt_pos.mpr (factor_mem hp).2
  have he : upper x z y p =
      upper (x*√q.1) (z*√q.1+y*q.2.1) (y*√q.2.2) (frame p) := by
    convert congrArg (upper x z y) (frame_rebuild hp).symm using 1
    simp only [upper,smul_add,smul_smul,add_smul,add_assoc,q]
  exact he ▸ frame_unique (frame_unit hp) (mul_pos hx h₁) (mul_pos hy h₂) _



def stack (p : Columns k × Columns m) : Columns (k+m) :=
  (Fin.append p.1.1 p.2.1, Fin.append p.1.2 p.2.2)


theorem stack_scatter (p : Columns k × Columns m) :
    scatter (stack p) = scatter p.1 + scatter p.2 := by
  simp [stack, scatter, colSq, colDot, Fin.sum_univ_add]


def topBlock (k m : ℕ) (p : Columns (k+m)) : Columns k :=
  (fun j => p.1 (Fin.castAdd m j), fun j => p.2 (Fin.castAdd m j))


theorem frame_gram (p : Columns k × Columns m) :
    scatter (topBlock k m (frame (stack p))) = gram p := by
  have he (x z y : ℝ) :
      topBlock k m (upper x z y (stack p)) = upper x z y p.1 := by
    ext i <;> simp [upper,stack,topBlock]
  simp only [frame,stack_scatter,he,upper_scatter]
  rfl


theorem factor_law (hk : 2 ≤ k) :
    (columnsLaw (0:Fin k → ℝ) 0).map (fun p => factor (scatter p)) = bartLaw k := by
  rw [← Function.comp_def,←Measure.map_map factor_measurable (scatter_measurable k),
    scatter_wishart hk,wishart_factor hk]


private theorem scatter_joint (H : Orthogonal k) (p : Columns k) :
    scatter (joint H p) = scatter p := by
  have he (x : Fin k → ℝ) : colSq (act H x) = colSq x := by
    simpa [act,colSq,colDot,sq] using rotate_dot (Unitary.linearIsometryEquiv H) x x
  simp only [scatter,joint,Prod.map,he]
  simp only [act,rotate_dot]


private theorem frame_joint (H : Orthogonal k) (p : Columns k) :
    frame (joint H p) = joint H (frame p) := by
  simp only [frame,scatter_joint]
  simp only [upper,joint,Prod.map,act,rotate_smul,rotate_add]



private theorem average_unit_frame (ψ : Test (Columns k)) {p q : Columns k}
    (hp : scatter p ∈ pd) (hq : scatter q ∈ pd) :
    (average ψ).reject (frame p) = (average ψ).reject (frame q) := by
  have h := (frame_unit hp).trans (frame_unit hq).symm
  simp only [scatter,Prod.mk.injEq] at h
  obtain ⟨H,h₁,h₂⟩ := Annulus.simultaneous h.2.2 h.1 h.2.1
  have he := invariant ψ H (frame p).1 (frame p).2
  rw [h₁,h₂] at he
  exact he.symm


private def eventTest {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    (hA : MeasurableSet A) : Test Ω :=
  ⟨A.indicator 1,measurable_one.indicator hA,fun _ => by
    simp only [Set.indicator,Pi.one_apply];split <;> simp⟩


private theorem central_event {A : Set (Columns k)} (hA : MeasurableSet A) (hk : 2 ≤ k) :
    (columnsLaw (0 : Fin k → ℝ) 0).real A =
      ∫ p, (average (eventTest hA)).reject p ∂columnsLaw 0 0 := by
  obtain ⟨u,hu⟩ := (directions_unit (⟨0,by omega⟩ : Fin k)).exists
  have h := average_power (eventTest hA) 0 0 u hu
  simp only [zero_smul, integral_const, probReal_univ, one_smul] at h
  rw [h,←integral_indicator_one hA]
  rfl


private theorem frame_average {A : Set (Columns k)} (hA : MeasurableSet A) (hk : 2 ≤ k)
    {p : Columns k} (hp : scatter p ∈ pd) :
    (average (eventTest hA)).reject (frame p) =
      (columnsLaw (0 : Fin k → ℝ) 0).real (frame ⁻¹' A) := by
  classical
  rw [central_event (frame_measurable k hA) hk]
  have he : (average (eventTest (frame_measurable k hA))).reject
      =ᵐ[columnsLaw 0 0] fun _ => (average (eventTest hA)).reject (frame p) := by
    filter_upwards [scatter_pd hk] with q hq
    rw [average_unit_frame _ hp hq]
    apply integral_congr_ae
    filter_upwards with H
    simp only [eventTest,Set.indicator,Pi.one_apply]
    exact if_congr (by rw [mem_preimage,frame_joint]) rfl rfl
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

/- The full thin frame Q, not merely K, is independent of the three
entries of the positive-diagonal triangular factor in `sec:pluglik`. -/

theorem frame_independent (hk : 2 ≤ k) :
    let μ := columnsLaw (0:Fin k → ℝ) 0
    μ.map (fun p => (factor (scatter p),frame p)) = (bartLaw k).prod (μ.map frame) := by
  classical
  intro μ
  let f := fun p : Columns k => factor (scatter p)
  have hf : Measurable f := factor_measurable.comp (scatter_measurable _)
  have hm := frame_measurable k
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let S := (fun p => (f p,frame p)) ⁻¹' (A ×ˢ B)
  have hS : MeasurableSet S := (hf.prodMk hm) (hA.prod hB)
  have hE (p : Columns k) (H : Orthogonal k) :
      (eventTest hS).reject (joint H p) =
      (f ⁻¹' A).indicator (1 : Columns k → ℝ) p *
        (eventTest hB).reject (joint H (frame p)) := by
    have he : joint H p ∈ S ↔ p ∈ f ⁻¹' A ∧ joint H (frame p) ∈ B := by
      change (f (joint H p) ∈ A ∧ frame (joint H p) ∈ B) ↔ _
      rw [frame_joint]
      unfold f
      rw [scatter_joint]
      rfl
    by_cases ha : p ∈ f ⁻¹' A <;> by_cases hb : joint H (frame p) ∈ B <;>
      simp [eventTest,Set.indicator,he,ha,hb]
  rw [←factor_law hk,Measure.map_apply (hf.prodMk hm) (hA.prod hB),
    Measure.map_apply hf hA,Measure.map_apply hm hB]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) |>.mp
  rw [ENNReal.toReal_mul]
  change μ.real S = μ.real (f ⁻¹' A) * μ.real (frame ⁻¹' B)
  rw [central_event hS hk,←integral_indicator_one (hf hA),←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [scatter_pd hk] with p hp
  rw [←frame_average hB hk hp]
  simp only [RotationAverage.average,hE,integral_const_mul]

end CLRT.Plug

