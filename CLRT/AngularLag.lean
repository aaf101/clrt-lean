module

public import CLRT.AngularLagRow
public import CLRT.AngularLagScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The moving angular coefficients and their calibrated remainder

A single geometric majorant controls all three coefficient arrays
before the common-segment cancellation. In particular, the error term
retains the full exponential factor uniformly over the row index.
-/

@[expose] public section
noncomputable section

open Set Filter CLRT.Kummer
namespace CLRT.Volterra

/-- `lem:flat`. Uniform bounds at the actual cutoff, for the lag
coefficients and for the residual after truncating at the same d.
The original angle at time ξ is b = v (Re L − ξ). -/
theorem lag_bounds (n : ℕ) {α d v W ε a S : ℝ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hW : 0 ≤ W) (he : v*(1+Real.exp ε)<1) (ha : 0 < a) (hS : 0 < S) :
    let c := zStar hα^2
    let F := Laplace.C₀ n hα
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℝ in atTop,
      ∀ s L : ℂ, ‖s+1/2‖ ≤ 1 → d+a ≤ L.re → ‖L‖ ≤ S →
      ∀ w : ℕ → ℝ → ℂ, (∀ m, ContinuousOn (w m) (Icc 0 d)) →
      (∀ m, ∀ x ∈ Icc 0 d, ‖w m x‖ ≤ W * Real.exp (ε*m)) →
      ∀ j : ℕ, ∀ ξ ∈ Icc 0 d,
        let b := v*(L.re-ξ)
        let M₀ := B s (L-ξ) c (fun m => w m ξ) j
        let Mq := B s (L-ξ) (knownCritical n α q) (fun m => w m ξ) j
        ‖Mq‖ * b^j ≤ C*ρ^j ∧
        (∀ r ∈ Icc (0:ℝ) d, ‖lagCoeff F s L c w j ξ r‖ * b^j ≤ C*ρ^j) ∧
        ‖Mq - M₀ - (∫ r in (0:ℝ)..d,
          (Real.exp (-q*r/2):ℂ) * lagCoeff F s L c w j ξ r)‖ * b^j ≤
          C*ρ^j*Real.exp (-q*d/2) := by
  intro c F
  let T := max 2 (S+d)
  have ht : 0 < T := (add_pos hS hd.1).trans_le (le_max_right _ _)
  obtain ⟨H,hH,hu⟩ := lag_scalar n hα hd ht
  obtain ⟨ρ,hρ,C,hC,hr⟩ := lag_row_bound hv.1 he ha T |W| hH
  rw [abs_of_nonneg hW] at hr
  refine ⟨ρ,hρ,C,hC,?_⟩
  filter_upwards [hu] with q hq
  intro s L hs hL hS' w _ hw j ξ hξ b M₀ Mq
  let l := L-(ξ:ℂ)
  have hl : a ≤ l.re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [hξ.2]
  have hlt : ‖l‖ ≤ T := by
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_max_right _ _))
    rw [Complex.norm_of_nonneg hξ.1]
    exact add_le_add hS' hξ.2
  have hcols := hq s l ((shift_norm hs).trans (le_max_left _ _)) hlt
  have hw' := fun m => hw m ξ hξ
  have heq : v*l.re = b := by rw [Complex.sub_re,Complex.ofReal_re]
  have row (g : ℕ → ℂ)
      (hg : ∀ m, ‖g m‖ ≤ H*Real.exp (H*Real.sqrt (m+1))) :
      ‖act (entry s l) (fun m => g m * w m ξ) j‖ * b^j ≤ C*ρ^j := by
    have h := hr (b := g) hs hl hlt zero_lt_one
      (fun m => (hg m).trans_eq (mul_one _).symm) hw' j
    rwa [heq,mul_one] at h
  refine ⟨row (fun m => M (s+m) (l*knownCritical n α q/2)) (fun m => (hcols m).1),
    fun r hr' => row (fun m => kernel_M F s l c m r) (fun m => (hcols m).2.1 r hr'),?_⟩
  unfold Mq M₀
  rw [lag_remainder hd (Laplace.lemma_cal n hα).1 _ _ _ _ _ _ _ _ hξ,← heq]
  exact hr hs hl hlt (Real.exp_pos _) (fun m => (hcols m).2.2) hw' j

end CLRT.Volterra
