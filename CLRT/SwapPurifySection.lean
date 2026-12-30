module

public import CLRT.SwapPurifyTail

/-!
# Sorting separately on acceptance and rejection

Write φ for the binary CLRT and ψ for the given rule. On acceptance,
sort the test max(ψ,φ), which already takes value one on rejection. On
rejection, sort min(ψ,φ), which takes value zero on acceptance. The two
nested upper intervals have the desired masses on their respective sides.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Swap
open Rearrange (sectionTest)

def topPart (ψ φ : Test Data) : Test Data where
  reject p := max (ψ.reject p) (φ.reject p)
  measurable := ψ.measurable.max φ.measurable
  bounds p := ⟨(ψ.bounds p).1.trans (le_max_left _ _),max_le (ψ.bounds p).2 (φ.bounds p).2⟩

def lowPart (ψ φ : Test Data) : Test Data where
  reject p := min (ψ.reject p) (φ.reject p)
  measurable := ψ.measurable.min φ.measurable
  bounds p := ⟨le_min (ψ.bounds p).1 (φ.bounds p).1,(min_le_left _ _).trans (ψ.bounds p).2⟩

/-- Appendix `sec:logproof`. Rearrange separately on the two sides of
the reference decision using nested unconditional upper intervals. -/
def splitReorder (n : ℕ) (ψ φ : Test Data) : Test Data where
  reject p := if φ.reject p = 0 then (reorder n (topPart ψ φ)).reject p
    else (reorder n (lowPart ψ φ)).reject p
  measurable := Measurable.ite (measurableSet_eq_fun φ.measurable measurable_const)
    (reorder n _).measurable (reorder n _).measurable
  bounds p := by split <;> exact (reorder n _).bounds p

theorem splitReorder_binary (n : ℕ) (ψ φ : Test Data) : (splitReorder n ψ φ).Binary := by
  intro p
  simp only [splitReorder]
  split <;> exact reorder_binary n _ p

private theorem split_identity (n : ℕ) (ψ φ : Test Data) (hb : φ.Binary) (p : Data)
    (he : (reorder n φ).reject p = φ.reject p) :
    (splitReorder n ψ φ).reject p + φ.reject p =
      (reorder n (topPart ψ φ)).reject p + (reorder n (lowPart ψ φ)).reject p ∧
    |(splitReorder n ψ φ).reject p - φ.reject p| =
      (reorder n (topPart ψ φ)).reject p - (reorder n (lowPart ψ φ)).reject p := by
  have hlo : (reorder n (lowPart ψ φ)).reject p ≤ φ.reject p :=
    (reorder_mono n (ψ := lowPart ψ φ) (φ := φ) (fun _ => min_le_right _ _) p).trans_eq he
  have hhi : φ.reject p ≤ (reorder n (topPart ψ φ)).reject p :=
    he.ge.trans (reorder_mono n (ψ := φ) (φ := topPart ψ φ) (fun _ => le_max_right _ _) p)
  rcases hb p with h|h
  · rw [h] at hlo
    have h0 := le_antisymm hlo ((reorder n (lowPart ψ φ)).bounds p).1
    simp [splitReorder,h,h0,abs_of_nonneg ((reorder n (topPart ψ φ)).bounds p).1]
  · rw [h] at hhi
    have h1 := le_antisymm ((reorder n (topPart ψ φ)).bounds p).2 hhi
    simp only [splitReorder,h,one_ne_zero,↓reduceIte,h1]
    exact ⟨add_comm _ _,(abs_sub_comm _ _).trans
      (abs_of_nonneg (sub_nonneg.mpr ((reorder n (lowPart ψ φ)).bounds p).2))⟩

variable {α : ℝ}

/-- `sec:logproof`. The section rejection mass is preserved, before
averaging over the signed projection and the second column. -/
theorem split_mass (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (y : ℝ × ℝ) :
    (∫ d, (splitReorder n ψ (knownRule n hα)).reject (y,d) ∂chiSqLaw (n+1)) =
      ∫ d, ψ.reject (y,d) ∂chiSqLaw (n+1) := by
  let φ := knownRule n hα
  let χ := splitReorder n ψ φ
  have hb : φ.Binary := clrt_binary (knownCritical_measurable n hα)
  have hi (τ : Test Data) : Integrable (fun d => τ.reject (y,d)) (chiSqLaw (n+1)) :=
    (sectionTest τ y).integrable _
  apply add_right_cancel (b := ∫ d, φ.reject (y,d) ∂chiSqLaw (n+1))
  rw [← integral_add (hi χ) (hi φ),← integral_add (hi ψ) (hi φ)]
  have he : (fun d => χ.reject (y,d) + φ.reject (y,d)) =ᵐ[chiSqLaw (n+1)]
      fun d => (reorder n (topPart ψ φ)).reject (y,d) + (reorder n (lowPart ψ φ)).reject (y,d) :=
    (residual_pos n).mono fun d hd =>
      (split_identity n ψ φ hb (y,d) (reorder_clrt n hα y hd)).1
  rw [integral_congr_ae he,integral_add (hi _) (hi _),reorder_mass,reorder_mass,
    ← integral_add (hi _) (hi _)]
  exact integral_congr_ae (ae_of_all _ fun _ => max_add_min _ _)

/-- `sec:logproof`. At fixed `(q,|z|)` the two changes in the CLRT
decision retain their combined probability. -/
theorem split_disagreement (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (y : ℝ × ℝ) :
    let φ := knownRule n hα
    (∫ d, |(splitReorder n ψ φ).reject (y,d) - φ.reject (y,d)| ∂chiSqLaw (n+1)) =
      ∫ d, |ψ.reject (y,d) - φ.reject (y,d)| ∂chiSqLaw (n+1) := by
  intro φ
  have hb : φ.Binary := clrt_binary (knownCritical_measurable n hα)
  have hi (τ : Test Data) : Integrable (fun d => τ.reject (y,d)) (chiSqLaw (n+1)) :=
    (sectionTest τ y).integrable _
  have he : (fun d => |(splitReorder n ψ φ).reject (y,d) - φ.reject (y,d)|) =ᵐ[chiSqLaw (n+1)]
      fun d => (reorder n (topPart ψ φ)).reject (y,d) - (reorder n (lowPart ψ φ)).reject (y,d) :=
    (residual_pos n).mono fun d hd =>
      (split_identity n ψ φ hb (y,d) (reorder_clrt n hα y hd)).2
  rw [integral_congr_ae he,integral_sub (hi _) (hi _),reorder_mass,reorder_mass,
    ← integral_sub (hi _) (hi _)]
  exact integral_congr_ae (ae_of_all _ fun _ =>
    (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _))

/-- `sec:logproof`. The two simultaneous rearrangements weakly raise
the integral against every increasing integrable likelihood weight. -/
theorem split_gain (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test Data) (y : ℝ × ℝ)
    {B : ℝ → ℝ} (hi : Integrable B (chiSqLaw (n+1))) (hm : MonotoneOn B (Ici 0)) :
    (∫ d, ψ.reject (y,d)*B d ∂chiSqLaw (n+1)) ≤
      ∫ d, (splitReorder n ψ (knownRule n hα)).reject (y,d)*B d ∂chiSqLaw (n+1) := by
  let φ := knownRule n hα
  let χ := splitReorder n ψ φ
  have hb : φ.Binary := clrt_binary (knownCritical_measurable n hα)
  have ht (τ : Test Data) : Integrable (fun d => τ.reject (y,d)*B d) (chiSqLaw (n+1)) :=
    (sectionTest τ y).mul_integrable hi
  apply (add_le_add_iff_right (∫ d, φ.reject (y,d)*B d ∂chiSqLaw (n+1))).mp
  have hg := add_le_add (reorder_gain n (topPart ψ φ) y hi hm) (reorder_gain n (lowPart ψ φ) y hi hm)
  refine le_trans (le_of_eq ?_) (hg.trans_eq ?_)
  · rw [← integral_add (ht _) (ht _),← integral_add (ht _) (ht _)]
    apply integral_congr_ae
    refine ae_of_all _ fun d => ?_
    simp only [← add_mul,topPart,lowPart,max_add_min]
  · rw [← integral_add (ht _) (ht _),← integral_add (ht χ) (ht φ)]
    apply integral_congr_ae
    filter_upwards [residual_pos n] with d hd
    rw [← add_mul,← add_mul]
    exact congrArg (· * B d) (split_identity n ψ φ hb (y,d) (reorder_clrt n hα y hd)).1.symm

end CLRT.Swap
