module

public import CLRT.Saddle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CLRT.Saddle
open Singularity
variable {j n : ℕ} {M b x r ρ P θ : ℝ} {f p a : ℂ → ℂ} {z w : ℂ}



private theorem lower_interior (hr : 0 < r) (hM : 0 < M)
    (hh : AnalyticOnNhd ℂ f (closedBall z r))
    (hc : ∀ y ∈ closedBall z r, ‖f y‖ ≤ M) (h0 : b ≤ (f z).re)
    (hw : w ∈ closedBall z (min (r/2) (b*r/(4*M)))) : b/2 ≤ (f w).re := by
  rw [mem_closedBall,dist_eq_norm,le_min_iff] at hw
  have hd := remainder hr hM hh hc hw.1 1
  simp [coeff] at hd
  have h₁ : ‖f w-f z‖ ≤ b/2 := by
    apply hd.trans
    calc
      _ ≤ 2*M/r*(b*r/(4*M)) := mul_le_mul_of_nonneg_left hw.2 (by positivity)
      _ = b/2 := by field_simp; ring
  have he := (Complex.abs_re_le_norm _).trans h₁
  rw [Complex.sub_re] at he
  linarith only [h0,(abs_le.mp he).1]

/-- The saddle proof uses the same local hypotheses as phase_control. -/
theorem phase_positive (hr : 0 < r) (hb : 0 < b) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P x : ℝ} {a p : ℂ → ℂ},
      AnalyticOnNhd ℂ a (closedBall (x:ℂ) r) →
      AnalyticOnNhd ℂ p (closedBall (x:ℂ) r) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖a z‖ ≤ M) →
      (∀ z ∈ closedBall (x:ℂ) r, ‖p z‖ ≤ M) →
      b ≤ (a x).re → b ≤ (deriv p x).re →
      (∀ t : ℝ, (t:ℂ) ∈ closedBall (x:ℂ) r → (a t).im = 0 ∧ (p t).im = 0) →
      ∀ j : ℕ, K*j ≤ P → 0 < (coeff (kernel p a P) x j).re := by
  let D := M/(r/2)
  have hD : 0 < D := by unfold D; positivity
  let δ := min (r/2/2) (b*(r/2)/(4*(M+D)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 2 * (δ/2) ≤ r := by linarith only [hr,show δ ≤ r/2/2 from min_le_left _ _]
  have hr' : 0 < r/2 := by positivity
  obtain ⟨K,hK,hh⟩ := positive (show 0 < b/2 by positivity) (show 0 < δ/2 by positivity) hM
  refine ⟨K,hK,?_⟩
  intro P x a p ha hp hA hB h₁ h₂ hre
  have hs : closedBall (x:ℂ) (2*(δ/2)) ⊆ closedBall (x:ℂ) r :=
    closedBall_subset_closedBall hδ'
  have ht : closedBall (x:ℂ) (r/2) ⊆ closedBall (x:ℂ) r :=
    closedBall_subset_closedBall (by linarith only [hr])
  have hder (z : ℂ) (hz : z ∈ closedBall (x:ℂ) (r/2)) : ‖deriv p z‖ ≤ M + D := by
    have hsub : closedBall z (r/2) ⊆ closedBall (x:ℂ) r :=
      closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hz])
    apply le_trans _ (le_add_of_nonneg_left hM.le)
    simpa [coeff,D] using coeff_bound hr' (hp.mono hsub) (fun y hy => hB y (hsub hy)) 1
  apply hh
  refine ⟨by positivity,by positivity,hM,hp.mono hs,ha.mono hs,fun z hz => hB z (hs hz),
    fun z hz => hA z (hs hz),?_⟩
  intro t ht'
  obtain ⟨ha',hp'⟩ := hre t (hs ht')
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht'
  have hpos : 0 < M+D := by positivity
  exact ⟨hp',ha',lower_interior hr' hpos (ha.mono ht) (fun z hz => (hA z (ht hz)).trans
    (le_add_of_nonneg_right hD.le)) h₁ ht',lower_interior hr' hpos (hp.deriv.mono ht)
    hder h₂ ht'⟩

end CLRT.Saddle

