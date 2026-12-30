module

public import CLRT.OracleBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Oracle
open FirstOrder Inversion

variable {α : ℝ} {n k : ℕ}

/-- The pointwise inequalities of `cor:rate`. The constants precede
all competitors and all alternatives. -/
theorem corollary_four_pointwise (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ C : Coordinates, ∀ ψ : Test (Columns (n+2)),
    let φ := (clrtLevel n hα).1
    WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ φ →
    ∀ (a b R : ℝ) (u : Fin (n+2) → ℝ), colSq u = 1 → 1 ≤ R → R^2 = a^2+b^2 →
      let P := columnsLaw (a • u) (b • u)
      let g := (∫ y, ψ.reject y ∂P) - (∫ y, φ.reject y ∂P)
      let D := 1 - miss (zStar hα) a - (∫ y, φ.reject y ∂P)
      0 ≤ g ∧ g ≤ D ∧ D ≤ K * Real.exp (-γ*a^2) / R^2 := by
  obtain ⟨K,γ,hK,hγ,h⟩ := scaled_bound n hα
  refine ⟨K,γ,hK,hγ,?_⟩
  intro C ψ φ hw a b R u hu hr he P g D
  obtain ⟨h₁,h₂⟩ := known_direction n hα C ψ u hu a b hw
  refine ⟨sub_nonneg.mpr h₁,sub_le_sub h₂ le_rfl,?_⟩
  apply (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr))).mpr
  rw [he,mul_comm]
  unfold D
  rw [sub_right_comm]
  exact h a b u hu


/-- A uniform bound on the gain at every direction propagates to the
averages over directions at each coefficient, before integrating in β. -/
theorem avg_gain {ψ φ : Test (Columns k)} {a b D : ℝ} (j : Fin k)
    (h : ∀ u : Fin k → ℝ, colSq u = 1 →
      let P := columnsLaw (a • u) (b • u)
      (∫ y, ψ.reject y ∂P) - (∫ y, φ.reject y ∂P) ∈ Icc (0:ℝ) D) :
    avgMiss φ (a,b) - avgMiss ψ (a,b) ∈ Icc (0:ℝ) D := by
  have ht : ∀ᵐ u ∂directions k,
      missAt φ (a,b) u - missAt ψ (a,b) u ∈ Icc (0:ℝ) D := by
    refine (directions_unit j).mono fun u hu => ?_
    rw [missAt,missAt,sub_sub_sub_cancel_left]
    exact h u hu
  unfold avgMiss
  rw [← integral_sub (missAt_int _ _) (missAt_int _ _)]
  have he := integral_mono_ae ((missAt_int φ (a,b)).sub (missAt_int ψ (a,b))) (integrable_const D)
    (ht.mono fun _ h' => h'.2)
  rw [integral_const,probReal_univ,one_smul] at he
  exact ⟨integral_nonneg_of_ae (ht.mono fun _ h' => h'.1),he⟩


private theorem int_profile (C : Coordinates) {w : ℝ → ℝ} (hi : (∫ β, w β) = 1)
    (ψ : Test (Columns k)) (R : ℝ) :
    Integrable (fun β => profile ψ R (coefficient C β)*w β) volume := by
  have hw : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  refine hw.bdd_mul (c := 1)
    ((profile_meas ψ R).comp (coefficient_continuous C).measurable).aestronglyMeasurable
    (ae_of_all _ fun β => ?_)
  have h : profile ψ R (coefficient C β) ∈ Icc (0:ℝ) 1 := avgMiss_mem _ _
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- A bound depending on the first mean only can be integrated against
the coefficient density, uniformly over arbitrary competing tests. -/
theorem wap_gain (j : Fin k) (C : Coordinates) {w : ℝ → ℝ} (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (ψ φ : Test (Columns k)) (R : ℝ) {F : ℝ → ℝ}
    (hf : Integrable (fun β => F (R*(coefficient C β).1)*w β) volume)
    (h : ∀ a b : ℝ, R^2 = a^2+b^2 → ∀ u : Fin k → ℝ, colSq u = 1 →
      let P := columnsLaw (a • u) (b • u)
      (∫ y, ψ.reject y ∂P) - (∫ y, φ.reject y ∂P) ∈ Icc (0:ℝ) (F a)) :
    fixedWAP C w ψ R - fixedWAP C w φ R ∈
      Icc (0:ℝ) (∫ β, F (R*(coefficient C β).1)*w β) := by
  have he : fixedWAP C w ψ R - fixedWAP C w φ R =
      averageError C w φ R - averageError C w ψ R := by
    rw [error_eq C hi,error_eq C hi,sub_sub_sub_cancel_left]
  rw [he,averageError,averageError,← integral_sub (int_profile C hi φ R) (int_profile C hi ψ R)]
  have hb (β : ℝ) : profile φ R (coefficient C β)*w β - profile ψ R (coefficient C β)*w β ∈
      Icc (0:ℝ) (F (R*(coefficient C β).1)*w β) := by
    have ht : R^2 = (R*(coefficient C β).1)^2 + (R*(coefficient C β).2)^2 := by
      rw [mul_pow,mul_pow,← mul_add,coefficient_unit,mul_one]
    have h' := avg_gain j (h _ _ ht)
    rw [← sub_mul]
    exact ⟨mul_nonneg h'.1 (hn β),mul_le_mul_of_nonneg_right h'.2 (hn β)⟩
  exact ⟨integral_nonneg (fun β => (hb β).1),
    integral_mono ((int_profile C hi φ R).sub (int_profile C hi ψ R)) hf fun β => (hb β).2⟩

end CLRT.Oracle
