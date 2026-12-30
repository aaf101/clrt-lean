module

public import CLRT.UpperAveragePath
public import CLRT.UpperAverageReal

/-!
# Exponential moments in slope coordinates

For the small-angle part of `sec:logproof`, use p=(b u,a/b).
The radius squared is then energy p. The integral estimate is imposed
on each closed band strictly inside the region |a| < |b|.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace CLRT.Upper
open FirstOrder Rates

/-- The integral estimate used for the gain side of `eq:ABC`. -/
def RatioMoment (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1, ∀ c ∈ Ioo (0:ℝ) (1/4), ∃ B : ℝ, 0 < B ∧
    ∀ ψ, feasible C n hα ψ →
      let g := profileGain ψ (clrtLevel n hα).1
      IntegrableOn (fun x => g x * Real.exp (c * energy x)) (band (n+2) r) ∧
        (∫ x in band (n+2) r, g x * Real.exp (c * energy x)) ≤ B

variable {k : ℕ} {a b R v : ℝ}

private theorem ratio_bound (hR : 0 < R) (he : a^2+b^2 = R^2)
    (hv : v ∈ Ioo (0:ℝ) (1/2)) (ha : a^2 < v*R^2) :
    b ≠ 0 ∧ |a/b| ≤ Real.sqrt (v/(1-v)) := by
  have h : 0 < 1-v := by linarith [hv.2]
  have hb : 0 < b^2 := by
    linarith only [he,ha,mul_pos h (sq_pos_of_pos hR)]
  refine ⟨fun h => by simp [h] at hb,Real.le_sqrt_of_sq_le ?_⟩
  rw [sq_abs,div_pow,div_le_div_iff₀ hb h]
  linarith only [ha,congrArg (v * ·) he]


private theorem ratio_coords (u : Fin k → ℝ) (hu : colSq u = 1)
    (hb : b ≠ 0) (he : a^2+b^2 = R^2) :
    energy (b • u, a/b) = R^2 ∧ (a/b) • (b • u) = a • u := by
  constructor
  · rw [energy,colSq_smul,hu,mul_one,← he]
    field_simp
    ring
  · rw [smul_smul,div_mul_cancel₀ _ hb]

private theorem large_tail (k : ℕ) (c : ℝ) {d : ℝ} (hd : d < v/2) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-v*R^2/2 + c*R) * R^k ≤ Real.exp (-d*R^2) := by
  have hv : 0 < v/2-d := sub_pos.mpr hd
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((c+k)/(v/2-d))]
    with R hr h
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp h) hr.le
  rw [← Real.exp_log (pow_pos hr k),← Real.exp_add,Real.exp_le_exp,Real.log_pow]
  linarith only [he,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr)
    (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]


/-- `sec:logproof`. A pointwise exponential bound on each strict
sub-band suffices for the unrestricted supremum. Near and beyond the
diagonal, use the large-angle CLRT acceptance bound. -/
theorem supremum_of_profile (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∀ d ∈ Ioo (0:ℝ) (1/4),
      ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ → ∀ p : E (n+2),
        |p.2| ≤ s → energy p = R^2 →
        profileGain ψ (clrtLevel n hα).1 p ≤ Real.exp (-d * R^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, G C n hα R ≤ Real.exp (-(1/4-ε)*R^2) := by
  intro ε hε
  obtain ⟨d,hd,hd'⟩ := exists_between (show max (1/4-ε) 0 < 1/4 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between (show 2*d < 1/2 by linarith)
  have hd₀ := (max_lt_iff.mp hd).2
  have hv₀ : 0 < v := by linarith
  have hs : Real.sqrt (v/(1-v)) ∈ Ioo (0:ℝ) 1 := by
    have hp : 0 < 1-v := by linarith
    exact ⟨by positivity,(Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact (div_lt_one hp).mpr (by linarith))⟩
  filter_upwards [h _ hs d ⟨hd₀,hd'⟩,large_tail (n+2) (1+2*Real.sqrt (knownCritical n α 0))
    (show d < v/2 by linarith),eventually_ge_atTop (2:ℝ)] with R h₁ h₂ hR
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  refine le_trans (b := Real.exp (-d * R^2)) ?_
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
      (max_lt_iff.mp hd).1.le) (sq_nonneg _)))
  rcases lt_or_ge (a^2) (v*R^2) with ha|ha
  · obtain ⟨hb,hq⟩ := ratio_bound (by linarith : 0 < R) he ⟨hv₀,hv'⟩ ha
    obtain ⟨hen,heq⟩ := ratio_coords u hu hb he
    have hp := h₁ ψ hw _ hq hen
    simp only [profileGain,heq] at hp
    exact hp
  · exact (large_angle n hα ψ u hu hR he ⟨hv₀.le,hv'.le⟩ ha).trans h₂

end CLRT.Upper

