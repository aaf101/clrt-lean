module

public import CLRT.ExactFavorComponents
public import CLRT.FavorMixRates
import all CLRT.ExactFavorBounds
import all CLRT.FavorMixPurify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed directional test after radial purification in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

open Rates (gain)

/-- Equal weights and removal of randomization in `sec:angular`.
The choice of components is independent of both the signal and its direction. -/
theorem equal_mixture (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) :
    ∃ (ψ χ : Test Data) (ε L : ℝ),
      let ρ := dirRule n hα (G n) (G_measurable n) ε L
      let μ := trio (asTest ψ (n+2)) (asTest χ (n+2)) ρ zero_lt_one
      0 < ε ∧ ψ.Binary ∧ χ.Binary ∧ ρ.Binary ∧
      CondSimilar α (asTest ψ (n+2)) ∧ CondSimilar α (asTest χ (n+2)) ∧
      CondSimilar α ρ ∧ CondSimilar α μ ∧
      (∀ a b : ℝ, a ≠ 0 → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
        0 < gain (columnsLaw (a • u) (b • u)) μ (clrtLevel n hα).1) ∧
      DirectionalWitness n hα (Polar.ordered μ) := by
  obtain ⟨ψ,χ,ε,L,_,hb,hb',hψ,hχ,h,hg⟩ := components n hα ht
  let ρ := dirRule n hα (G n) (G_measurable n) ε L
  let μ := trio (asTest ψ (n+2)) (asTest χ (n+2)) ρ zero_lt_one
  have hs : CondSimilar α μ := trio_similar hψ hχ h.similar zero_lt_one
  have hx (S T : Fin (n+2) → ℝ) : μ.reject (-S,T) = μ.reject (S,T) := by
    simp only [μ,trio,(separate_signs ψ S T).1,(separate_signs χ S T).1,ρ,h.evenS]
  have hy (S T : Fin (n+2) → ℝ) : μ.reject (S,-T) = μ.reject (S,T) := by
    simp only [μ,trio,(separate_signs ψ S T).2,(separate_signs χ S T).2,ρ,h.evenT]
  have hpower (m v : Fin (n+2) → ℝ) : gain (columnsLaw m v) μ (clrtLevel n hα).1 ≤
      gain (columnsLaw m v) (Polar.ordered μ) (clrtLevel n hα).1 :=
    sub_le_sub (Polar.ordered_power μ hx m v) le_rfl
  have hpos (a b : ℝ) (ha : a ≠ 0) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
      0 < gain (columnsLaw (a • u) (b • u)) μ (clrtLevel n hα).1 := by
    unfold μ
    rw [trio_gain,one_mul]
    exact div_pos (hg _ _ ha u hu).2 (by positivity)
  refine ⟨ψ,χ,ε,L,h.scale_pos,hb,hb',dirRule_binary n hα (G_measurable n) ε L,
    hψ,hχ,h.similar,hs,hpos,Polar.ordered_binary _,Polar.ordered_similar hs,
    Polar.ordered_evenS μ hx,Polar.ordered_evenT μ hy,
    fun a b ha u hu => (hpos a b ha u hu).trans_le (hpower _ _),?_⟩
  intro a ha
  obtain ⟨c,hc,hc'⟩ := Favor.preferred_abs h.toDirectional ha
  refine ⟨c/(2+1),by positivity,?_⟩
  filter_upwards [hc'] with b hb
  refine le_trans ?_ (hpower _ _)
  unfold μ
  rw [trio_gain,one_mul,show c/(2+1) * axisRate n |b| / b^2 =
      (c*axisRate n |b|/b^2)/(2+1) by ring]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_of_le (hg _ _ ha _ (Outer.axis_unit n)).1.le hb) (by positivity)


/-- The preferred-direction witness for `thm:rates` (ii) obtained by
the specific `sec:angular` construction. -/
theorem witness (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) :
    ∃ τ, DirectionalWitness n hα τ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := equal_mixture n hα ht
  exact ⟨_,h⟩

/-- The auxiliary profile used in the cap integrals is bounded by the
printed profile and dominates it up to a multiple and the uniform t⁻²
term already present in `sec:angular`. -/
theorem profile_compare (n : ℕ) (ht : 2 ≤ t) (hx : x ∈ Icc (-1:ℝ) 1) :
    P n t x ≤ envelope n t x ∧ envelope n t x ≤ scale t + 4*P n t x := by
  have hp := (P_mem n ht hx).1
  have hs := (scale_mem ht).1
  rcases n with _|_|n
  · rw [envelope];exact ⟨le_rfl,by linarith⟩
  · obtain ⟨ha,hb⟩ := compare_one ht hx
    exact ⟨by linarith,hb⟩
  · rw [envelope];exact ⟨le_rfl,by linarith⟩

private theorem estimate {M D p q X Y A J : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hc : 0 < c) (hM : 0 < M) (hA : 0 < A)
    (hJ : 0 < J) (hp : p ≤ q) (hq : q ≤ 1/t^2 + 4*p)
    (hX : ε*A*J*(c*p/t^2 - D/t^4) ≤ X) (hY : Y ≤ M*ε^2*A*J*p/t^2) :
    A*(c/4*ε*q/t^2 - (D+c/4)*ε/t^4 - M*ε^2*q/t^2) ≤ (X-Y)/J := by
  have he : c/4*q/t^2 - (D+c/4)/t^4 ≤ c*p/t^2-D/t^4 := by
    have hf := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < t^2)).mp
      (show q-4*p ≤ 1/t^2 by linarith only [hq])) hc.le
    field_simp
    linarith only [hf]
  rw [le_div_iff₀ hJ]
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ ε*A*J by positivity)
  have hv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (show 0 ≤ M*ε^2*A*J by positivity)) (sq_nonneg t)
  simp only [div_eq_mul_inv] at hu hv hX hY ⊢
  linarith only [hu,hv,hX,hY]


/-- `sec:angular`. Leading gain and both error terms with the
printed envelope, before choosing ε. The outer Gaussian factor
exp(−a²/2) has been divided out of both sides. -/
theorem shell_expansion (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 < C) :
    ∃ c D M : ℝ, 0 < c ∧ 0 < D ∧ 0 < M ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {ε L : ℝ}, ChangeEstimate n hα (G n) ε L C → L ≤ t → 0 ≤ ε →
      ∀ a b : ℝ, 0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      a*sinh (a*zStar hα)*(c*ε*envelope n t (u 0)/t^2 - D*ε/t^4 -
        M*ε^2*envelope n t (u 0)/t^2) ≤ exact_favorAverage n α ε L a b u t := by
  obtain ⟨c,D,hc,hD,hg⟩ := exact_main_rate n hα
  obtain ⟨M,hM,hr⟩ := exact_remainder_bound n hα hC
  refine ⟨c/4,D+c/4,M,by positivity,by positivity,hM,?_⟩
  filter_upwards [hg,hr,eventually_ge_atTop (2:ℝ)] with t h1 h2 ht
  intro ε L he hL hε a b ha hab hb ht' u hu
  let H := fun v => mainTerm n α (G n) ε t a v u * exp (b*t*colDot v u)
  let E := fun v => (mainTerm n α (G n) ε t a v u - exact_scaledGain n α ε L a u (t • v)) *
    exp (b*t*colDot v u)
  have hi : Integrable H (directions (n+2)) := (exact_main_average ht hu α ε a (b*t)).1
  obtain ⟨hj,hy⟩ := h2 he hL a b ha hab hb ht' u hu
  have eq : ray (exact_scaledGain n α ε L a u) b u t =
      (∫ v, H v ∂directions (n+2)) - ∫ v, E v ∂directions (n+2) := by
    rw [← integral_sub hi (show Integrable E _ from hj)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only [H,E]
    ring
  rw [exact_favorAverage,eq]
  obtain ⟨hp,hq⟩ := profile_compare n ht (first_mem hu)
  exact estimate (by linarith) hε hc hM
    (mul_pos ha (sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1)))
    (radialWeight_pos n _) hp hq (h1 a b ha hab hb ht' u hu ε hε)
    ((le_abs_self _).trans hy)

end CLRT.ExactFavor
