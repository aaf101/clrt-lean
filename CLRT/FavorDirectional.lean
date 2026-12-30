module

public import CLRT.FavorRay
public import CLRT.FavorMainRate
public import CLRT.FavorOuter
public import CLRT.FavorTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp


/-! One fixed perturbation in the preferred direction in `sec:angular`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CLRT.Favor
open Real FirstOrder Oracle
variable {n : ℕ} {u : Fin (n+2) → ℝ} {a b B d r t ε α z C c γ L : ℝ}
open Conditional

private theorem absorb {M J A U X Y D : ℝ} (hM : M*ε ≤ c/2) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hJ : 0 < J) (hU : 0 ≤ U) (hD : ε*C ≤ D)
    (hx : ε*A*J*(c*U/t^2-C/t^4) ≤ X)
    (hy : Y ≤ M*ε^2*A*J*U/t^2) :
    A*(ε*c/2*U/t^2-D/t^4) ≤ (X-Y)/J := by
  rw [le_div_iff₀ hJ]
  have e := mul_le_mul_of_nonneg_right hM (show 0 ≤ ε*A*J*U/t^2 by positivity)
  have d := mul_le_mul_of_nonneg_right hD (show 0 ≤ A*J/t^4 by positivity)
  simp only [div_eq_mul_inv] at hx hy e d ⊢
  linarith only [hx,hy,e,d]

private theorem central_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 < C) :
    ∃ c M D : ℝ, 0 < c ∧ 0 < M ∧ 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {ε L : ℝ}, ChangeEstimate n hα (g n) ε L C → L ≤ t → 0 ≤ ε → M*ε ≤ c/2 →
      ∀ a b : ℝ, 0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      a*sinh (a*zStar hα)*(ε*c/2*P n t (u 0)/t^2 - max C (ε*D)/t^4) ≤
        favorAverage n α ε L a b u t := by
  obtain ⟨c,D,hc,hD,hg⟩ := main_rate n hα
  obtain ⟨M,hM,hr⟩ := remainder_bound n hα hC
  refine ⟨c,M,D,hc,hM,hD,?_⟩
  filter_upwards [hg,hr,eventually_ge_atTop (2:ℝ)] with t h1 h2 ht
  intro ε L he hL hε he' a b ha hab hb ht' u hu
  let H := fun v => mainTerm n α (g n) ε t a v u * exp (b*t*colDot v u)
  let E := fun v => (mainTerm n α (g n) ε t a v u - scaledGain n α ε L a u (t • v)) *
    exp (b*t*colDot v u)
  have hi : Integrable H (directions (n+2)) := (main_average ht hu α ε a (b*t)).1
  obtain ⟨hj,hy⟩ := h2 he hL a b ha hab hb ht' u hu
  have eq : ray (scaledGain n α ε L a u) b u t =
      (∫ v, H v ∂directions (n+2)) - ∫ v, E v ∂directions (n+2) := by
    rw [← integral_sub hi (show Integrable E _ from hj)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only [H,E]
    ring
  rw [favorAverage,eq]
  have hA := mul_pos ha (sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1))
  exact absorb he' hε hA.le (radialWeight_pos n _) (P_mem n ht (first_mem hu)).1.le
    (le_max_right _ _) (h1 a b ha hab hb ht' u hu ε hε) hy

private theorem outer_eq (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b ε L : ℝ) :
    outerGain (favorAverage n α ε L) a b u = Rates.gain (columnsLaw (a • u) (b • u))
        (dirRule n hα (g n) (g_measurable n) ε L) (clrtLevel n hα).1 := by
  rw [outerGain,(average_integral hα hu a b ε L).2,←mul_assoc,←exp_add,
    show -(a^2)/2 + a^2/2 = 0 by ring,exp_zero,one_mul]

/-- `sec:angular`. The perturbation and starting radius are fixed before
choosing any alternative. The same rule gives both loss bounds and the
preferred-direction gain. -/
theorem directional (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ ψ K, Directional n hα ψ K := by
  obtain ⟨C,η,hC,hη,h⟩ := change_bounds n hα (show (0:ℝ)<2 by norm_num)
  obtain ⟨c,M,D,hc,hM,_,ht⟩ := central_bound n hα hC
  obtain ⟨L,hl⟩ := eventually_atTop.1 (ht.and (eventually_ge_atTop (2:ℝ)))
  have hL := (hl L le_rfl).2
  let ε := min η (min 1 (c/2/M))
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have he' : M*ε ≤ c/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp ((min_le_right _ _).trans (min_le_right _ _))
  have he : ChangeEstimate n hα (g n) ε L C :=
    h (g_measurable n) hL ⟨hε.le,min_le_left _ _⟩ fun t ht N hN =>
      (field_sq n (hL.trans ht) hN).trans (P_mem n (hL.trans ht) (first_mem hN)).2
  have hmax : 0 < max C (ε*D) := hC.trans_le (le_max_left _ _)
  have hlow (a b : ℝ) (ha : 0 < a) (_hb : 0 ≤ b) (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
      (t : ℝ) (hlt : L ≤ t) :
      -(max C (ε*D)*a^2*exp (max C (ε*D)*a)) ≤ favorAverage n α ε L a b u t := by
    refine le_trans (neg_le_neg ?_) (average_crude hα hu he hlt ha.le b)
    have hcε : C*ε ≤ max C (ε*D) :=
      (mul_le_of_le_one_right hC.le hε1).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcε (sq_nonneg _))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le))
      (exp_pos _).le (by positivity)
  obtain ⟨K,hK,hk,hp⟩ := outer n (zStar_spec hα).1 (show 0 < ε*c/2 by positivity)
    hmax hL (favorAverage n α ε L)
    (fun a b _ _ u hu => (average_integral hα hu a b ε L).1)
    (fun _ _ _ _ _ _ _ ht => average_zero ht) hlow
    (fun a b ha _ u hu t hlt hab hb ht =>
      (hl t hlt).1 he hlt hε.le he' a b ha hab hb ht u hu)
  have hs := dirRule_signs n hα (g_measurable n) ε L (fun t _ x _ => g_odd n t x)
  refine ⟨_,K,hK,he.similar (g_measurable n),fun S T => (hs S T).1,
    fun S T => (hs S T).2,?_,?_⟩
  · intro a b ha hb u hu
    simpa only [outer_eq hα hu] using hk a b ha hb u hu
  · intro a ha
    simpa only [outer_eq hα (Outer.axis_unit n)] using hp a ha

end CLRT.Favor
