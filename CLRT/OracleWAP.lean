module

public import CLRT.OracleGain
public import CLRT.OracleDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Oracle
open FirstOrder Inversion

private theorem integrable_weight {w : ℝ → ℝ} (hi : (∫ β, w β) = 1) (C : Coordinates)
    (R : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun β => Real.exp (-γ * (R*(coefficient C β).1)^2) * w β) volume := by
  have hw : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  have hm := (coefficient_continuous C).fst
  refine hw.bdd_mul (c := 1) ((continuous_const.mul ((continuous_const.mul hm).pow 2)).rexp.aestronglyMeasurable) (ae_of_all _ fun β => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _)


/-- Average-power part of `cor:rate`. A single constant and a single
radius threshold apply to the entire class, including randomized
competitors chosen separately for each radius. -/
theorem corollary_four_wap (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ β, 0 ≤ w β)
    (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, ∀ ψ : Test (Columns (n+2)),
      let φ := (clrtLevel n hα).1
      WeaklyImproves (structuralLaw C (n+2)) (fun θ => θ.1 = C.β₀) ψ φ →
      fixedWAP C w ψ R - fixedWAP C w φ R ∈ Icc (0:ℝ) (M/R^3) := by
  obtain ⟨K,γ,hK,hγ,h⟩ := corollary_four_pointwise n hα
  obtain ⟨L,hL,hb⟩ := density_envelope C hw hn hi hc hγ
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [hb,eventually_ge_atTop (1:ℝ)] with R hR hr
  intro ψ φ hψ
  have hpos := zero_lt_one.trans_le hr
  let F := fun a : ℝ => K * Real.exp (-γ*a^2) / R^2
  let f := fun β => Real.exp (-γ * (R*(coefficient C β).1)^2) * w β
  have he : (fun β => F (R*(coefficient C β).1)*w β) = fun β => K/R^2 * f β := by
    funext β
    unfold F f
    ring
  have hfi : Integrable (fun β => F (R*(coefficient C β).1)*w β) volume := by
    rw [he]
    exact (integrable_weight hi C R hγ).const_mul _
  have h₁ := wap_gain 0 C hn hi ψ φ R (F := F) hfi fun a b hab u hu => by
    obtain ⟨hp,hs,hd⟩ := h C ψ hψ a b R u hu hr hab
    exact ⟨hp,hs.trans hd⟩
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  rw [he,integral_const_mul]
  have he' : K / R^2 * (∫ β, f β) = K * (R * (∫ β, f β)) / R^3 := by field_simp
  rw [he']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hK.le) (by positivity)

end CLRT.Oracle
