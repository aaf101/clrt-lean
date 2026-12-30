module

public import CLRT.HighRateDefs
public import CLRT.RateOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of the direction-averaged upper bound in `sec:fisher`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace CLRT.High
open Rates FirstOrder Inversion

variable {n : ℕ} {α : ℝ} {hα : α ∈ Ioo (0:ℝ) 1} {w : ℝ → ℝ}

private theorem away_from_null {a R γ : ℝ} (hγ : 0 < γ) (ha : R^2 ≤ 2*a^2) :
    R^2 * Real.exp (-γ*a^2) ≤ (4/γ) * Real.exp (-(γ/2)*a^2) := by
  have he : R^2 ≤ 4/γ * Real.exp (γ/2*a^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    linarith only [mul_le_mul_of_nonneg_right ha hγ.le,Real.add_one_le_exp (γ/2*a^2)]
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  ring_nf

/-- `sec:fisher`. Near the null use the direction-averaged estimate.
Away from the null the oracle bound absorbs two more powers of R. -/
theorem Fisher.envelope (h : Fisher n hα) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ C ψ, feasible C n hα ψ → invariant ψ →
      ∀ R : ℝ, 1 ≤ R → ∀ a b : ℝ, a^2+b^2 = R^2 →
        ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
          gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1 ≤
            K/R^4 * Real.exp (-γ*a^2) := by
  obtain ⟨B,g,hB,hg,hf⟩ := h
  obtain ⟨A,c,hA,hc,ho⟩ := Oracle.corollary_four_pointwise n hα
  refine ⟨max (4*B) (A*(4/c)),min g (c/2),by positivity,by positivity,?_⟩
  intro C ψ hψ hi R hR a b he u hu
  have hp := zero_lt_one.trans_le hR
  have ht {K γ : ℝ} (hK : K ≤ max (4*B) (A*(4/c))) (hγ : min g (c/2) ≤ γ) :
      K * Real.exp (-γ*a^2) ≤ max (4*B) (A*(4/c)) * Real.exp (-min g (c/2)*a^2) :=
    mul_le_mul hK (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (sq_nonneg _)))
      (Real.exp_pos _).le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < R^4)]
  rcases le_total (a^2) (b^2) with hab|hab
  · have hb : b ≠ 0 := by intro hh; subst b; nlinarith
    have hq : R^4 ≤ 4*b^4 := by
      have hs := pow_le_pow_left₀ (sq_nonneg R) (show R^2 ≤ 2*b^2 by linarith) 2
      linarith
    refine (mul_le_mul_of_nonneg_right hq (feasible_nonneg hψ a b u hu)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hf C ψ hψ hi a b u hu hab hb)
      (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc]
    exact ht (le_max_left _ _) (min_le_left _ _)
  · obtain ⟨_,hg',hd⟩ := ho C ψ hψ a b R u hu hR he.symm
    refine (mul_le_mul_of_nonneg_left (hg'.trans hd) (by positivity : 0 ≤ R^4)).trans ?_
    rw [show R^4 * (A * Real.exp (-c*a^2) / R^2) = A * (R^2 * Real.exp (-c*a^2))
      by field_simp]
    refine (mul_le_mul_of_nonneg_left (away_from_null hc (by linarith)) hA.le).trans ?_
    rw [← mul_assoc]
    exact ht (le_max_right _ _) (min_le_right _ _)

/-- Uniform upper bound on the invariant optimum in `thm:rates` (ii). -/
theorem Fisher.I_upper (h : Fisher n hα) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : Coordinates, ∀ R : ℝ, 1 ≤ R → I C n hα R ≤ K/R^4 := by
  obtain ⟨K,γ,hK,hγ,hb⟩ := h.envelope
  refine ⟨K,hK,?_⟩
  intro C R hR
  refine csSup_le (values_nonempty 0 _ _ _ _ ⟨feasible_self C n hα,invariant_data _⟩) ?_
  rintro _ ⟨ψ,⟨hψ,hi⟩,a,b,he,u,hu,rfl⟩
  refine (hb _ ψ hψ hi R hR a b he u hu).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
    (sq_nonneg _))

theorem density_integral (hi : (∫ β, w β) = 1) {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable (fun x => f x*w x) volume := by
  have hw : Integrable w volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hi)
  exact hw.bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun x =>
    by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)

/-- `thm:rates` (ii). Averaging a general competitor over rotations
preserves its weighted power. Only an order 1/R mass of coefficients
contributes to the integrated envelope. -/
theorem Fisher.A_upper (h : Fisher n hα) (C : Coordinates) (hw : Measurable w)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, A C n hα w R ≤ M/R^5 := by
  obtain ⟨K,γ,hK,hγ,hb⟩ := h.envelope
  obtain ⟨L,hL,hd⟩ := Oracle.density_envelope C hw hn hi hc hγ
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [hd,eventually_ge_atTop (1:ℝ)] with R hR hr
  have hp := zero_lt_one.trans_le hr
  let F := fun a : ℝ => K/R^4 * Real.exp (-γ*a^2)
  let f := fun β => Real.exp (-γ*(R*(coefficient C β).1)^2)
  have he : (fun β => F (R*(coefficient C β).1)*w β) = fun β => K/R^4 * (f β*w β) :=
    funext fun _ => mul_assoc _ _ _
  have hfi : Integrable (fun β => F (R*(coefficient C β).1)*w β) volume := by
    rw [he]
    have hm := (coefficient_continuous C).fst
    have hf : Measurable f := (continuous_const.mul ((continuous_const.mul hm).pow 2)).rexp.measurable
    exact (density_integral hi hf fun β => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _))⟩).const_mul _
  refine csSup_le ⟨_,_,feasible_self C n hα,rfl⟩ ?_
  rintro _ ⟨ψ,hψ,rfl⟩
  obtain ⟨hf,hin,hwap⟩ := symmetrize hψ
  rw [← hwap w R]
  have hu := Oracle.wap_gain 0 C hn hi _ (clrtLevel n hα).1 R (F := F) hfi
    (fun a b hab u hu => ⟨feasible_nonneg hf a b u hu,hb _ _ hf hin R hr a b hab.symm u hu⟩)
  apply hu.2.trans
  rw [he,integral_const_mul,show K/R^4*(∫ β, f β*w β) = K*(R*(∫ β, f β*w β))/R^5 by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hK.le) (by positivity)

end CLRT.High
