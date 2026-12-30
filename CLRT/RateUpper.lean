module

public import CLRT.RateComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Rates
open FirstOrder

/-- `cor:rate` implies the unrestricted upper bound in `thm:rates`
for k at least four, and the weaker inverse-square bound in smaller
dimensions. The constant is independent of the coordinate frame. -/
theorem G_upper (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : Coordinates, ∀ R : ℝ, 1 ≤ R → G C n hα R ≤ K/R^2 := by
  obtain ⟨K,γ,hK,hγ,h⟩ := Oracle.corollary_four_pointwise n hα
  refine ⟨K,hK,fun C R hR => csSup_le
    (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_⟩
  rintro _ ⟨ψ,hw,a,b,he,u,hu,rfl⟩
  obtain ⟨_,hg,hd⟩ := h C ψ hw a b R u hu hR he.symm
  refine (hg.trans hd).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _)))

/-- Upper bound for A_R from `cor:rate`, before imposing the stronger
requirements exploited in Appendix G. -/
theorem A_upper_cube (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1)
    (hc : ContinuousAt w C.β₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, A C n hα w R ≤ M/R^3 := by
  obtain ⟨M,hM,h⟩ := Oracle.corollary_four_wap n hα C hw hn hi hc
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with R hr
  refine csSup_le ⟨_,_,feasible_self C n hα,rfl⟩ ?_
  rintro _ ⟨ψ,hψ,rfl⟩
  exact (hr ψ hψ).2


/-- The precise upper estimate still needed for `eq:uniformsharp`.
The test and direction are quantified after the radius threshold. -/
def UniformUpper (C : Coordinates) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ ψ, feasible C n hα ψ →
    ∀ a b : ℝ, ∀ u : Fin (n+2) → ℝ, colSq u = 1 → a ≠ 0 → a^2+b^2 = R^2 →
      gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
        a^2 * Real.exp (-(1/4-ε)*R^2)

theorem UniformUpper.G_bound {C : Coordinates} {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1}
    (h : UniformUpper C n hα) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      G C n hα R ≤ R^2 * Real.exp (-(1/4-ε)*R^2) := by
  intro ε hε
  filter_upwards [h ε hε] with R hr
  refine csSup_le (values_nonempty 0 _ _ _ _ (feasible_self C n hα)) ?_
  rintro _ ⟨ψ,hψ,a,b,he,u,hu,rfl⟩
  by_cases ha : a = 0
  · subst a
    rw [zero_smul,feasible_null hψ]
    positivity
  · exact (hr ψ hψ a b u hu ha he).trans (mul_le_mul_of_nonneg_right
      (by linarith only [he,sq_nonneg b]) (Real.exp_pos _).le)

end CLRT.Rates
