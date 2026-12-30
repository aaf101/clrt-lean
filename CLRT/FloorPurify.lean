module

public import CLRT.FloorTilt
public import CLRT.Rates

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace CLRT.Floor

variable {k : ℕ} {α ξ : ℝ} {φ : Test Data}

private theorem kernel_mono (j : Fin k) (i : Alt) (hξ : 0 ≤ ξ)
    (y : ℝ × ℝ) (hy : ξ < y.1) :
    MonotoneOn (fun x => K (sphereF j) i (y,x)) (Ici (endpoint ξ y.1 y.2)) := by
  intro x hx v hv hxv
  have h := likelihoodDiff_mono (kernel_conditions j).monotone i.a i.b y.2
    (hξ.trans_lt hy) (endpoint_nonneg hξ hy y.2) hx hv hxv
  unfold likelihoodDiff at h
  exact (sub_le_sub_iff_right _).mp ((div_le_div_iff_of_pos_right (sq_pos_of_pos i.ha)).mp h)

/-- `eq:uniformsharp`. The geometric mixture preserves each central
size restriction and pointwise agreement on the fixed set. -/
theorem mix_calibrated (ψ : ℕ → Test Data)
    (hc : ∀ j, (ψ j).reject ∈ calibratedTests (centralData k) coordQ α (agreement ξ) φ.reject) :
    (Rates.mix ψ).reject ∈ calibratedTests (centralData k) coordQ α (agreement ξ) φ.reject := by
  refine ⟨(Rates.mix ψ).measurable, (Rates.mix ψ).bounds, ?_, ?_⟩
  · intro x hx
    have he (j : ℕ) : (ψ j).reject x = φ.reject x := (hc j).2.2.1 hx
    simp only [Rates.mix,he]
    exact (Rates.weight_sum.mul_right (φ.reject x)).tsum_eq.trans (one_mul _)
  · intro s hs
    exact Rates.mix_size _ ψ _ (fun j => (hc j).2.2.2 s hs)

private theorem rearrange_kernel (n : ℕ) (hξ : 0 ≤ ξ) (hb : φ.Binary) (ψ : Test Data)
    (hc : ψ.reject ∈ calibratedTests (centralData (n+2)) coordQ α (agreement ξ) φ.reject) :
    ∃ χ : Test Data, χ.Binary ∧
      χ.reject ∈ calibratedTests (centralData (n+2)) coordQ α (agreement ξ) φ.reject ∧
      ∀ i : Alt, (∫ p, ψ.reject p * K (sphereF (0 : Fin (n+2))) i p ∂centralData (n+2)) ≤
        ∫ p, χ.reject p * K (sphereF (0 : Fin (n+2))) i p ∂centralData (n+2) := by
  have hi := (kernel_conditions (0 : Fin (n+2))).shifted
  rw [centralData_factor] at hc hi ⊢
  obtain ⟨χ,hb',hc',hg⟩ := purify_calibrated _ _ (chiSqLaw_tail_strict n)
    (α := α) hξ hb ψ hc
  exact ⟨χ,hb',hc',fun i => hg _ (hi i) (kernel_mono _ i hξ)⟩

/-- `eq:uniformsharp`. Rearranging the mixed test once more yields
one binary test with the same calibration and agreement, and weakly
larger power at every mean. -/
theorem purify_power (n : ℕ) (hξ : 0 ≤ ξ) (hb : φ.Binary) (ψ : Test Data)
    (hc : ψ.reject ∈ calibratedTests (centralData (n+2)) coordQ α (agreement ξ) φ.reject) :
    ∃ χ : Test Data, χ.Binary ∧
      χ.reject ∈ calibratedTests (centralData (n+2)) coordQ α (agreement ξ) φ.reject ∧
      ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        meanPower ψ a b u ≤ meanPower χ a b u := by
  obtain ⟨χ,hb',hc',hg⟩ := rearrange_kernel n hξ hb ψ hc
  refine ⟨χ,hb',hc',?_⟩
  intro a b u hu
  by_cases ha : a = 0
  · subst a
    have hs := calibrated_condSimilar (Nat.succ_pos _) ψ hc
    have ht := calibrated_condSimilar (Nat.succ_pos _) χ hc'
    rw [meanPower,meanPower,zero_smul,condSimilar_null hs,condSimilar_null ht]
  let i : Alt := ⟨|a|,|b|,abs_pos.mpr ha,abs_nonneg b⟩
  have h : meanPower ψ i.a i.b u ≤ meanPower χ i.a i.b u := by
    rw [mixture_power 0 i hu, mixture_power 0 i hu]
    exact mul_le_mul_of_nonneg_left (hg i) (Real.exp_pos _).le
  simpa only [i,meanPower_abs _ _ _ hu] using h

end CLRT.Floor
