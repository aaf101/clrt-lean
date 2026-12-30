module

public import CLRT.FloorPurify

/-!
# A single nonrandomized test for the logarithmic lower bound

All component tests use the same agreement set. Their constants may
depend on the tilt. Choosing a component after fixing the tolerance
does not change the mixed and rearranged test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace CLRT.Floor

variable {k : ℕ} {α ξ c : ℝ}

private theorem weight_pos (j : ℕ) : 0 < Rates.weight j := by
  unfold Rates.weight
  positivity

private theorem single_component (φ : Test Data) (ψ : ℕ → Test Data)
    {τ δ : ℕ → ℝ} (hd : ∀ j, 0 < δ j)
    (hg : ∀ j, TiltBound k φ (ψ j) (δ j) (τ j)) (j : ℕ) :
    TiltBound k φ (Rates.mix ψ) (Rates.weight j * δ j) (τ j) := by
  intro a b u hu ha
  let μ := columnsLaw (a • u) (b • u)
  let σ := fun i => asTest (ψ i) k
  have hn (i) : 0 ≤ Rates.gain μ (σ i) (asTest φ k) :=
    (mul_nonneg (mul_nonneg (hd i).le (sq_nonneg _)) (Real.exp_pos _).le).trans
      (hg i a b u hu ha)
  rw [mul_assoc (Rates.weight j),mul_assoc (Rates.weight j)]
  exact (mul_le_mul_of_nonneg_left (hg j a b u hu ha) (weight_pos j).le).trans
    (Rates.component_le_gain μ σ (asTest φ k) hn j)

private def tilt (j : ℕ) : ℝ := 1/2 - 1 / ((j:ℝ)+3)

private theorem tilt_mem (j : ℕ) : tilt j ∈ Ioo (0:ℝ) (1/2) := by
  refine ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < (j:ℝ)+3)).mpr ?_),
    sub_lt_self _ (by positivity)⟩
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem tilt_limit : Tendsto tilt atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  unfold tilt
  simpa only [sub_zero] using (h.const_div_atTop 1).const_sub (1/2)

/-- `eq:uniformsharp`. One binary rule simultaneously retains a
positive constant for each tilt of any prescribed countable family.
No common lower bound on those constants is required. -/
theorem simultaneous (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 0 < c) (he : (chiSqLaw 1).real (Iic c) = 1-α)
    (τ : ℕ → ℝ) (hτ : ∀ j, τ j ∈ Ioo 0 (min (1/2) (c/2))) :
    ∃ χ : Test Data, ∃ δ : ℕ → ℝ,
      Improvement (n+2) α ξ (knownRule n hα) χ (δ 0) ∧
      ∀ j, 0 < δ j ∧ TiltBound (n+2) (knownRule n hα) χ (δ j) (τ j) := by
  choose ψ d hd hb hs hg using fun j =>
    fixed_tilt_calibrated n hα hξ hc he (hτ j).1 (hτ j).2
  have hm := mix_calibrated (φ := knownRule n hα) ψ hs
  obtain ⟨χ,hb',hχ,hg'⟩ := purify_power n hξ
    (φ := knownRule n hα) (clrt_binary (knownCritical_measurable n hα)) (Rates.mix ψ) hm
  let δ := fun j => Rates.weight j * d j
  have hp (j) : 0 < δ j := mul_pos (weight_pos j) (hd j)
  have ht (j) : TiltBound (n+2) (knownRule n hα) χ (δ j) (τ j) := by
    intro a b u hu ha
    exact (single_component (knownRule n hα) ψ hd hg j a b u hu ha).trans
      (sub_le_sub (hg' a b u hu) le_rfl)
  exact ⟨χ,δ,improvement_of_tilt (Nat.succ_pos _) (hτ 0).1.le (hp 0) hb' hχ (ht 0),
    fun j => ⟨hp j,ht j⟩⟩

private theorem compare_exponents {ε τ δ : ℝ} (hδ : 0 < δ) (hτ : 1/2-ε < τ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-(1/4+ε)*R^2) ≤ δ * Real.exp (-(1-τ)*R^2/2) := by
  let d := -(1/4+ε) + (1-τ)/2
  have hd : d < 0 := by unfold d; linarith
  have ht := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hd)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with R hR
  rw [show -(1/4+ε)*R^2 = d * R^2 + -(1-τ)*R^2/2 by unfold d; ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hR.le (Real.exp_pos _).le

/-- `thm:log`, lower bound in `eq:uniformsharp`, including the boundary
`c = 1`. The binary rule, the agreement cutoff and the improvement
constant are fixed before the tolerance, radius, shifts and direction. -/
theorem uniform_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hc : 1 ≤ c) (he : (chiSqLaw 1).real (Iic c) = 1-α) :
    ∃ ψ : Test Data, ∃ δ : ℝ, Improvement (n+2) α ξ (knownRule n hα) ψ δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ,
        colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
        a^2 * Real.exp (-(1/4+ε)*R^2) ≤
          meanPower ψ a b u - meanPower (knownRule n hα) a b u := by
  have hτ (j) : tilt j ∈ Ioo 0 (min (1/2) (c/2)) := by
    rw [min_eq_left (by linarith : 1/2 ≤ c/2)]
    exact tilt_mem j
  obtain ⟨ψ,δ,hψ,hg⟩ := simultaneous n hα hξ (zero_lt_one.trans_le hc) he tilt hτ
  refine ⟨ψ,δ 0,hψ,?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (tilt_limit.eventually
    (lt_mem_nhds (show 1/2-ε < (1/2:ℝ) from sub_lt_self _ hε))).exists
  filter_upwards [compare_exponents (hg j).1 hj hε] with R hR
  intro a b u hu ha hs
  have h := (hg j).2 a b u hu ha
  rw [hs,mul_comm (δ j),mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans h

end CLRT.Floor
