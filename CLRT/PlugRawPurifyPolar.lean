module

public import CLRT.PlugRawPurifyLaw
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


open RotationAverage

theorem seed_map (hm : 2 ≤ m) :
    (directions m).map (seed hm) = volume.restrict (Icc (0:ℝ) 1) := by
  have hh (u : Fin m → ℝ) : seed hm u ∈ Icc (0:ℝ) 1 :=
    ⟨ProbabilityTheory.cdf_nonneg _ _,ProbabilityTheory.cdf_le_one _ _⟩
  apply Measure.ext_of_Iic
  intro p
  rw [Measure.map_apply (seed_measurable hm) measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hp : p < 0
  · have h₁ : seed hm ⁻¹' Iic p = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u h => hp.not_ge ((hh u).1.trans h)
    have h₂ : Iic p ∩ Icc (0:ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hp.not_ge (h.2.1.trans h.1)
    simp [h₁,h₂]
  by_cases hq : 1 < p
  · have h₁ : seed hm ⁻¹' Iic p = univ :=
      eq_univ_of_forall fun u => (hh u).2.trans hq.le
    have h₂ : Iic p ∩ Icc (0:ℝ) 1 = Icc 0 1 :=
      inter_eq_self_of_subset_right fun _ h => h.2.trans hq.le
    simp [h₁,h₂]
  have h₀ := le_of_not_gt hp
  have h₁ := le_of_not_gt hq
  have h₂ : Iic p ∩ Icc (0:ℝ) 1 = Icc 0 p :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans h₁⟩⟩
  rw [h₂]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_Icc_lt_top.ne) |>.mp
  change Measure.real _ _ = Measure.real _ _
  rw [Real.volume_real_Icc,sub_zero,max_eq_left h₀]
  exact seed_uniform hm ⟨h₀,h₁⟩

/-- A statistic unchanged by left rotation of the residual block is
independent of the first residual direction. -/
theorem independent_direction {X : Type*} [MeasurableSpace X]
    (j : Fin m) (s t : Fin k → ℝ) {f : Columns k × Columns m → X} (hf : Measurable f)
    (hi : ∀ H : Orthogonal m, ∀ p, f (spin H p) = f p) :
    let μ := (columnsLaw s t).prod (columnsLaw (0 : Fin m → ℝ) 0)
    μ.map (fun p => (f p,direction p.2.1)) = (μ.map f).prod (directions m) := by
  intro μ
  let U := fun p : Columns k × Columns m => direction p.2.1
  have hU : Measurable U := direction_measurable.comp (measurable_fst.comp measurable_snd)
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply (hf.prodMk hU) (hA.prod hB),Measure.map_apply hf hA]
  let g : Test (Fin m → ℝ) :=
    ⟨B.indicator 1,measurable_one.indicator hB,fun _ => by
      simp only [Set.indicator,Pi.one_apply]; split <;> simp⟩
  let S := (fun p => (f p,U p)) ⁻¹' (A ×ˢ B)
  have hS : MeasurableSet S := (hf.prodMk hU) (hA.prod hB)
  let ψ : Test (Columns k × Columns m) :=
    ⟨S.indicator 1,measurable_one.indicator hS,fun _ => by
      simp only [Set.indicator,Pi.one_apply]; split <;> simp⟩
  have hψ (p : Columns k × Columns m) (H : Orthogonal m) :
      ψ.reject (spin H p) =
        (f ⁻¹' A).indicator (1 : Columns k × Columns m → ℝ) p * g.reject (act H (U p)) := by
    have he : U (spin H p) = act H (U p) := spin_direction H p.2.1
    have hc : spin H p ∈ S ↔ f p ∈ A ∧ act H (U p) ∈ B := by
      change f (spin H p) ∈ A ∧ U (spin H p) ∈ B ↔ _
      rw [hi,he]
    have hd : p ∈ f ⁻¹' A ↔ f p ∈ A := Iff.rfl
    by_cases h : f p ∈ A <;> by_cases j : act H (U p) ∈ B <;>
      simp [ψ,g,Set.indicator,hc,hd,h,j]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) |>.mp
  rw [ENNReal.toReal_mul]
  change μ.real S = μ.real _ * (directions m).real B
  rw [← integral_indicator_one hS,← integral_indicator_one (hf hA),
    ← integral_indicator_one hB,← integral_mul_const]
  change (∫ p, ψ.reject p ∂μ) =
    ∫ p, (f ⁻¹' A).indicator (1 : Columns k × Columns m → ℝ) p *
      (∫ v, g.reject v ∂directions m) ∂μ
  rw [spin_average]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (norm_positive_ae j))] with p hp
  have hu : colSq (U p) = 1 := by
    apply direction_unit
    intro h
    simp [h,colSq] at hp
  simp only [hψ,integral_const_mul,Polar.haar_unit g j (U p) hu]

/-- Conditional on fitted columns and residual scatter, the first
residual direction has the uniform spherical law. -/
theorem polar_law (j : Fin m) (s t : Fin k → ℝ) :
    let μ := (columnsLaw s t).prod (columnsLaw (0 : Fin m → ℝ) 0)
    μ.map (fun p => ((p.1,Plug.scatter p.2),direction p.2.1)) =
      (μ.map (fun p => (p.1,Plug.scatter p.2))).prod (directions m) := by
  apply independent_direction j s t
    (measurable_fst.prodMk ((Plug.scatter_measurable m).comp measurable_snd))
  intro H p
  have hs (X : Fin m → ℝ) : colSq (act H X) = colSq X := by
    simpa [act,colSq,colDot,sq] using rotate_dot (Unitary.linearIsometryEquiv H) X X
  simp only [Function.comp_apply,spin,Plug.scatter,joint,Prod.map,hs]
  simp only [act,rotate_dot]

/-- The uniform seed in `sec:plugangle` is independent of the projected
Gram statistic for every pair of fitted means. -/
theorem uniform_seed_law (hm : 2 ≤ m) (s t : Fin k → ℝ) :
    let μ := (columnsLaw s t).prod (columnsLaw (0 : Fin m → ℝ) 0)
    μ.map (fun p => (Plug.gram p,seed hm (direction p.2.1))) =
      (μ.map Plug.gram).prod (volume.restrict (Icc (0:ℝ) 1)) := by
  intro μ
  have h := independent_direction ⟨0,by omega⟩ s t (Plug.gram_measurable k m) spin_gram
  have hg : Measurable (fun p : Columns k × Columns m =>
      (Plug.gram p,direction p.2.1)) :=
    (Plug.gram_measurable k m).prodMk
      (direction_measurable.comp (measurable_fst.comp measurable_snd))
  rw [← seed_map hm]
  conv => rhs; lhs; rw [← Measure.map_id (μ := μ.map Plug.gram)]
  rw [Measure.map_prod_map _ _ measurable_id (seed_measurable hm),← h,
    Measure.map_map (measurable_id.prodMap (seed_measurable hm)) hg]
  rfl

end CLRT.PlugRaw

