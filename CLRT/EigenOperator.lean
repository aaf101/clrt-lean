module

public import CLRT.EigenMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compactness and spectral completeness of the Green operator in `eq:profile`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology InnerProductSpace Module.End
open scoped ENNReal symmDiff RealInnerProductSpace
namespace CLRT.Eigen
open Real

variable {C x y a b : ℝ}

def piece (C r : ℝ) : H C →L[ℝ] H C :=
  (2/weight r) • rankOne ℝ (step C r) (step C r)

/-- The inverse weighted Sturm–Liouville operator for `eq:profile`, expressed
as an integral of positive rank-one maps. -/
def green (C : ℝ) : H C →L[ℝ] H C :=
  ∫ r in Icc (0:ℝ) C, piece C r

private theorem piece_cont (C : ℝ) : Continuous (piece C) := by
  have h : Continuous (fun x : ℝ => rankOne ℝ (step C x) (step C x)) :=
    ((rankOne ℝ).continuous.comp (step_cont C)).clm_apply (step_cont C)
  exact (continuous_const.div weight_cont (fun x => (weight_pos x).ne')).smul h

private theorem piece_compact (C r : ℝ) : IsCompactOperator (piece C r) := by
  have h := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (step C r))
  exact (h.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (step C r))).smul (2/weight r)


/-- The compact operators form a closed linear subspace. Every piece in
the Green representation in `eq:profile` belongs to it. -/
theorem green_compact (hC : 0 < C) : IsCompactOperator (green C) := by
  let K := compactOperator (RingHom.id ℝ) (H C) (H C)
  have hk : IsClosed (K : Set (H C →L[ℝ] H C)) := isClosed_setOfPred_isCompactOperator
  have h₀ : volume (Icc (0:ℝ) C) ≠ 0 := by rw [volume_Icc,sub_zero]; positivity
  have h₁ : volume (Icc (0:ℝ) C) ≠ ∞ := by rw [volume_Icc]; finiteness
  have ht : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) C), piece C x ∈ K :=
    ae_of_all _ (piece_compact C)
  change green C ∈ K
  rw [green,← measure_smul_setAverage _ h₁]
  exact K.smul_mem _ (K.convex.set_average_mem hk h₀ h₁ ht (piece_cont C).integrableOn_Icc)

theorem green_form (f g : H C) :
    ⟪g, green C f⟫ =
      ∫ r in Icc (0:ℝ) C, 2/weight r * (⟪step C r, f⟫ * ⟪step C r, g⟫) := by
  have hi : IntegrableOn (fun r => piece C r f) (Icc (0:ℝ) C) :=
    ((piece_cont C).clm_apply continuous_const).integrableOn_Icc
  rw [green,ContinuousLinearMap.integral_apply (piece_cont C).integrableOn_Icc,
    ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards with r
  change ⟪g, (2/weight r) • (⟪step C r,f⟫ • step C r)⟫ = _
  rw [inner_smul_right,inner_smul_right,real_inner_comm (step C r) g]

theorem green_symmetric (C : ℝ) : (green C).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪green C f,g⟫ = ⟪f,green C g⟫
  rw [real_inner_comm,green_form,green_form]
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp; rw [mul_comm ⟪_,f⟫])


theorem green_strict (hC : 0 < C) (f : H C) (hf : f ≠ 0) :
    0 < ⟪f, green C f⟫ := by
  have hn : ¬∀ r ∈ Icc (0:ℝ) C, ⟪step C r,f⟫ = 0 := fun h => hf (step_separates hC f h)
  push Not at hn
  obtain ⟨r,hr,he⟩ := hn
  have ht : Continuous (fun x => ⟪step C x,f⟫) := (step_cont C).inner continuous_const
  rw [green_form,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hC.le]
  apply intervalIntegral.integral_pos hC
    ((continuous_const.div weight_cont (fun x => (weight_pos x).ne')).mul
      (ht.mul ht)).continuousOn
  · exact fun x _ => mul_nonneg (div_pos two_pos (weight_pos x)).le (mul_self_nonneg _)
  exact ⟨r,hr,mul_pos (div_pos two_pos (weight_pos r)) (mul_self_pos.mpr he)⟩

theorem green_injective (hC : 0 < C) : Function.Injective (green C) := by
  intro f g he
  apply sub_eq_zero.mp
  by_contra hn
  have ht := green_strict hC (f-g) hn
  rw [map_sub,he,sub_self,inner_zero_right] at ht
  exact lt_irrefl _ ht

/-- Spectral theorem for the Green operator in `eq:profile`. -/
theorem green_complete (hC : 0 < C) :
    (⨆ t : ℝ, eigenspace (green C).toLinearMap t)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (green_compact hC)
    (green_symmetric C)


theorem eigen_pos (hC : 0 < C) {f : H C} (hf : f ≠ 0) (he : green C f = a • f) :
    0 < a := by
  have h := green_strict hC f hf
  rw [he,inner_smul_right] at h
  exact pos_of_mul_pos_left h (real_inner_self_pos.mpr hf).le

/-- The positive-eigenvalue modes alone separate the weighted space in
`eq:profile`. No residual component belongs to a null eigenspace. -/
theorem modes_total (hC : 0 < C) (g : H C)
    (hg : ∀ (a : ℝ) (f : H C), 0 < a → f ≠ 0 → green C f = a • f → ⟪g,f⟫ = 0) :
    g = 0 := by
  have hl : (⨆ t : ℝ, eigenspace (green C).toLinearMap t) ≤
      LinearMap.ker (innerSL ℝ g).toLinearMap := by
    refine iSup_le fun a f hf => ?_
    by_cases h : f = 0
    · simp [h]
    have he : green C f = a • f := mem_eigenspace_iff.mp hf
    exact hg _ _ (eigen_pos hC h he) h he
  apply (Submodule.mem_bot ℝ).mp
  rw [← green_complete hC,Submodule.mem_orthogonal']
  exact fun _ hf => hl hf

end CLRT.Eigen

