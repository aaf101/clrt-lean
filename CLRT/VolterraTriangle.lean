module

public import CLRT.VolterraIntegralWeight
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping Laplace contributions on a triangle

For the cancellation in `lem:flat`, use the total lag η = ξ + r and
the share t = ξ / η. A shear on the plane followed by ordinary scaling
of one interval gives both the triangular domain and the factor η.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Volterra

/-- The part of the convolution where the total lag stays below d. -/
def lagTriangle (d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ d}

theorem measurable_lagTriangle (d : ℝ) : MeasurableSet (lagTriangle d) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

variable {d : ℝ} {F : ℝ → ℝ → ℂ}

private theorem triangle_section (F : ℝ → ℝ → ℂ) (d ξ : ℝ) :
    (∫ r, (lagTriangle d).indicator (Function.uncurry F) (ξ,r)) =
      (Icc 0 d).indicator (fun x => ∫ r in (0:ℝ)..d-x, F x r) ξ := by
  by_cases h : ξ ∈ Icc 0 d
  · rw [indicator_of_mem h,intervalIntegral.integral_of_le (sub_nonneg.mpr h.2),
      ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    congr 1
    funext r
    have he : (ξ,r) ∈ lagTriangle d ↔ r ∈ Icc 0 (d-ξ) := by
      simp only [lagTriangle,mem_ofPred_eq,mem_Icc,h.1,true_and,le_sub_iff_add_le',add_comm ξ r]
    by_cases hr : r ∈ Icc 0 (d-ξ) <;> simp [indicator,he,hr]
  · rw [indicator_of_notMem h]
    have hn (r : ℝ) : (ξ,r) ∉ lagTriangle d :=
      fun h' => h ⟨h'.1,(le_add_of_nonneg_right h'.2.1).trans h'.2.2⟩
    simp only [indicator_of_notMem (hn _),integral_zero]

private theorem triangle_section_sum (F : ℝ → ℝ → ℂ) (d η : ℝ) :
    (∫ ξ, (lagTriangle d).indicator (Function.uncurry F) (ξ,η-ξ)) =
      (Icc 0 d).indicator (fun x => ∫ ξ in (0:ℝ)..x, F ξ (x-ξ)) η := by
  by_cases h : η ∈ Icc 0 d
  · rw [indicator_of_mem h,intervalIntegral.integral_of_le h.1,
      ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    congr 1
    funext ξ
    have he : (ξ,η-ξ) ∈ lagTriangle d ↔ ξ ∈ Icc 0 η := by
      simp only [lagTriangle,mem_ofPred_eq,mem_Icc,add_sub_cancel,h.2,and_true,sub_nonneg]
    by_cases hξ : ξ ∈ Icc 0 η <;> simp [indicator,he,hξ]
  · rw [indicator_of_notMem h]
    have hn (ξ : ℝ) : (ξ,η-ξ) ∉ lagTriangle d := by
      rintro ⟨h₁,h₂,h₃⟩
      exact h ⟨h₁.trans (sub_nonneg.mp h₂),by simpa only [add_sub_cancel] using h₃⟩
    simp only [indicator_of_notMem (hn _),integral_zero]

/-- `lem:flat`. The integral over the triangle can be grouped by total lag. -/
theorem triangle_group (hd : 0 ≤ d)
    (hi : IntegrableOn (Function.uncurry F) (lagTriangle d)) :
    (∫ ξ in (0:ℝ)..d, ∫ r in (0:ℝ)..d-ξ, F ξ r) =
      ∫ η in (0:ℝ)..d, ∫ ξ in (0:ℝ)..η, F ξ (η-ξ) := by
  let H := (lagTriangle d).indicator (Function.uncurry F)
  have hH : Integrable H ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff (measurable_lagTriangle _)).mpr hi
  have hp := measurePreserving_prod_sub (volume : Measure ℝ) volume
  have he := hp.measurable.measurableEmbedding (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,h⟩
    exact Prod.ext rfl (by dsimp; linarith))
  have hh := hp.integral_comp he H
  have hcomp : Integrable (fun p : ℝ × ℝ => H (p.1,p.2-p.1)) (volume.prod volume) :=
    hp.integrable_comp_of_integrable hH
  rw [integral_prod_symm _ hcomp,integral_prod H hH] at hh
  simp only [H,triangle_section,triangle_section_sum,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc] at hh
  rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
  exact hh.symm

theorem lag_scale (F : ℝ → ℝ → ℂ) (η : ℝ) :
    (∫ ξ in (0:ℝ)..η, F ξ (η-ξ)) =
      (η:ℂ) * ∫ t in (0:ℝ)..1, F (t*η) ((1-t)*η) := by
  by_cases hn : η = 0
  · simp [hn]
  have he := intervalIntegral.integral_comp_mul_right
    (a := 0) (b := 1) (fun ξ => F ξ (η-ξ)) hn
  simp only [zero_mul,one_mul] at he
  simp_rw [sub_mul,one_mul]
  rw [he,← Complex.real_smul,smul_inv_smul₀ hn]

/-- `lem:flat`. The triangular change of variables on the common
lag interval, with the factor η from ξ = tη. -/
theorem triangle_integral (hd : 0 ≤ d)
    (hi : IntegrableOn (Function.uncurry F) (lagTriangle d)) :
    (∫ ξ in (0:ℝ)..d, ∫ r in (0:ℝ)..d-ξ, F ξ r) =
      ∫ η in (0:ℝ)..d, (η:ℂ) * ∫ t in (0:ℝ)..1, F (t*η) ((1-t)*η) := by
  rw [triangle_group hd hi]
  exact intervalIntegral.integral_congr (fun η _ => lag_scale F η)

end CLRT.Volterra
