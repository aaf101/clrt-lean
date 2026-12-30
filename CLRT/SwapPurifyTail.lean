module

public import CLRT.Known

/-!
# Rearranging the residual conditional on the two other statistics

Under the central law the last coordinate is continuous and positive
almost surely. At a fixed pair of first coordinates, replace a test by
the upper interval of the same residual mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Swap
open Rearrange

theorem residual_pos (n : ℕ) : ∀ᵐ d ∂chiSqLaw (n+1), 0 < d := by
  have hn : ∀ᵐ d ∂chiSqLaw (n+1), d ≠ 0 := by simp [ae_iff]
  exact ((chiSqLaw_nonneg _).and hn).mono fun _ h => h.1.lt_of_ne h.2.symm

/-- Appendix `sec:logproof`. Rearrange over the full positive residual
interval at fixed `(q, |z|)`. -/
def reorder (n : ℕ) (ψ : Test Data) : Test Data where
  reject p := (upper (chiSqLaw (n+1)) 0
    (mass (chiSqLaw (n+1)) 0 (sectionTest ψ p.1))).reject p.2
  measurable := by
    have h₁ : MeasurableSet {p : Data | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h₂ := measurableSet_lt ((tail_measurable (chiSqLaw (n+1))).comp measurable_snd)
      ((measurable_mass (chiSqLaw (n+1)) (l := fun _ => 0) measurable_const ψ).comp measurable_fst)
    exact (measurable_one.indicator (h₁.inter h₂))
  bounds _ := (upper _ _ _).bounds _

theorem reorder_binary (n : ℕ) (ψ : Test Data) : (reorder n ψ).Binary := by
  intro p
  simp only [reorder,upper,indicator,Pi.one_apply]
  split <;> simp

theorem reorder_mono (n : ℕ) {ψ φ : Test Data} (h : ψ.reject ≤ φ.reject) :
    (reorder n ψ).reject ≤ (reorder n φ).reject := by
  rintro ⟨y,d⟩
  have he : mass (chiSqLaw (n+1)) 0 (sectionTest ψ y) ≤
      mass (chiSqLaw (n+1)) 0 (sectionTest φ y) := by
    rw [mass_eq,mass_eq]
    exact integral_mono ((sectionTest ψ y).integrable _) ((sectionTest φ y).integrable _)
      (fun x => h (y,x))
  simp only [reorder,upper,indicator,mem_ofPred_eq,Pi.one_apply]
  split
  · rename_i ht
    rw [ite_eq_left ⟨ht.1,ht.2.trans_le he⟩]
  · split <;> simp

private theorem inside_eq (n : ℕ) (ψ : Test ℝ) :
    (inside 0 ψ).reject =ᵐ[chiSqLaw (n+1)] ψ.reject :=
  (residual_pos n).mono fun _ hd => indicator_of_mem (show _ ∈ Ioi (0:ℝ) from hd) _

theorem reorder_mass (n : ℕ) (ψ : Test Data) (y : ℝ × ℝ) :
    (∫ d, (reorder n ψ).reject (y,d) ∂chiSqLaw (n+1)) =
      ∫ d, ψ.reject (y,d) ∂chiSqLaw (n+1) :=
  (upper_mass _ (chiSqLaw_tail_strict n) (sectionTest ψ y)).trans
    (integral_congr_ae (inside_eq n (sectionTest ψ y)))

theorem reorder_gain (n : ℕ) (ψ : Test Data) (y : ℝ × ℝ)
    {B : ℝ → ℝ} (hi : Integrable B (chiSqLaw (n+1))) (hb : MonotoneOn B (Ici 0)) :
    (∫ d, ψ.reject (y,d) * B d ∂chiSqLaw (n+1)) ≤
      ∫ d, (reorder n ψ).reject (y,d) * B d ∂chiSqLaw (n+1) :=
  le_trans (le_of_eq (integral_congr_ae ((inside_eq n (sectionTest ψ y)).symm.mul
    (ae_eq_refl B)))) (upper_gain _ (chiSqLaw_tail_strict n) _ hi hb)

private def cut (n : ℕ) (α : ℝ) (y : ℝ × ℝ) :=
  let c := knownCritical n α y.1
  max 0 (y.1 + c - y.2^2/c - y.2^2/y.1)

private theorem clrt_threshold (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (y : ℝ × ℝ) {d : ℝ} (hd : 0 < d) :
    (knownRule n hα).reject (y,d) = if cut n α y < d then 1 else 0 := by
  let c := knownCritical n α y.1
  have hc : 0 < c := (Calibration.cutoff_spec (chiCalibration n) hα (le_max_right _ _)).1
  have he : c < lrStatistic (d+y.2^2/y.1) y.1 y.2 ↔ cut n α y < d := by
    rw [← not_le,lr_le_iff _ _ _ _ hc,not_le,cut,max_lt_iff,and_iff_right hd]
    dsimp only [c]
    constructor <;> intro h <;> linarith only [h]
  change (if c < lrStatistic (d+y.2^2/y.1) y.1 y.2 then (1:ℝ) else 0) = _
  simp only [he]

/-- The CLRT is already an upper residual interval. Sorting it fixes its
decision at every positive residual, including at the critical point. -/
theorem reorder_clrt (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (y : ℝ × ℝ) {d : ℝ} (hd : 0 < d) :
    (reorder n (knownRule n hα)).reject (y,d) = (knownRule n hα).reject (y,d) := by
  let μ := chiSqLaw (n+1)
  have ht : mass μ 0 (sectionTest (knownRule n hα) y) = tail μ (cut n α y) := by
    unfold mass tail
    rw [integral_congr_ae (inside_eq n _),← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ((residual_pos n).mono fun x hx => ?_)
    exact clrt_threshold n hα y hx
  have hc : 0 ≤ cut n α y := le_max_left _ _
  have he := (chiSqLaw_tail_strict n).lt_iff_gt hd.le hc
  unfold μ at ht
  rw [clrt_threshold n hα y hd]
  simp only [reorder,upper,indicator,mem_ofPred_eq,ht,hd,true_and,he,Pi.one_apply]

end CLRT.Swap
