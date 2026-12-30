module

public import CLRT.ExactFavorUniform
public import CLRT.ExactFavorMain
public import CLRT.ExactFavorRay
public import CLRT.FavorTarget
import all CLRT.FavorDirectional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaled central gain on the preferred axis in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CLRT.ExactFavor
open Real

open Favor FirstOrder Oracle
variable {a b B d r t ε α z C c γ L x : ℝ} {n : ℕ} {u : Fin (n+2) → ℝ}

open Conditional

theorem exact_central_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 < C) :
    ∃ c M D : ℝ, 0 < c ∧ 0 < M ∧ 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {ε L : ℝ}, ChangeEstimate n hα (G n) ε L C → L ≤ t → 0 < ε → M*ε ≤ c/2 →
      ∀ a b : ℝ, 0 < a → a ≤ 3*b → b/2 ≤ t → t ≤ 2*b →
      ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
      a*sinh (a*zStar hα)*(c/2*P n t (u 0)/t^2 - max C D/t^4) ≤
        exact_favorAverage n α ε L a b u t / ε := by
  obtain ⟨c,D,hc,hD,hg⟩ := exact_main_rate n hα
  obtain ⟨M,hM,hr⟩ := exact_remainder_bound n hα hC
  refine ⟨c,M,D,hc,hM,hD,?_⟩
  filter_upwards [hg,hr,eventually_ge_atTop (2:ℝ)] with t h1 h2 ht
  intro ε L he hL hε he' a b ha hab hb ht' u hu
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
  have hA := mul_pos ha (sinh_pos_iff.mpr (mul_pos ha (zStar_spec hα).1))
  rw [le_div_iff₀ hε]
  refine le_trans (le_of_eq ?_) (Favor.absorb he' hε.le hA.le (radialWeight_pos n _) (P_mem n ht (first_mem hu)).1.le
    (mul_le_mul_of_nonneg_left (le_max_right C D) hε.le)
    (h1 a b ha hab hb ht' u hu ε hε.le) ((le_abs_self _).trans hy))
  ring

def response (n : ℕ) (α ε L a b : ℝ) (u : Fin (n+2) → ℝ) (t : ℝ) :=
  exact_favorAverage n α ε L a b u t / ε

theorem response_gain (hα : α ∈ Ioo (0:ℝ) 1) (hu : colSq u = 1) (a b ε L : ℝ) :
    outerGain (response n α ε L) a b u = Rates.gain (columnsLaw (a • u) (b • u))
        (dirRule n hα (G n) (G_measurable n) ε L) (clrtLevel n hα).1 / ε := by
  unfold outerGain response
  rw [integral_div,(exact_average_integral hα hu a b ε L).2,←mul_div_assoc,
    ←mul_assoc,←exp_add,show -(a^2)/2 + a^2/2 = 0 by ring,exp_zero,one_mul]


/-- `sec:angular`. Both negative envelopes are proportional to ε, and
their common coefficient is independent of the perturbation size. -/
structure SmallDirectional (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ψ : Test (Columns (n+2))) (K ε : ℝ) : Prop extends Directional n hα ψ K where
  scale_pos : 0 < ε
  scaled : ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ u : Fin (n+2) → ℝ, colSq u = 1 →
    let g := Rates.gain (columnsLaw (a • u) (b • u)) ψ (clrtLevel n hα).1;
      -(ε*(K*a^2*exp (-(a^2)/2+K*a))) ≤ g ∧ (a ≤ 3*b →
          -(ε*(K*a^2*exp (-(a^2)/2)*cosh (a*zStar hα)/(1+b)^4)) ≤ g)


private theorem lower_scale {x y : ℝ} (hx : 0 ≤ x) (hε : ε ∈ Ioc (0:ℝ) 1)
    (h : -x ≤ y/ε) : -x ≤ y ∧ -(ε*x) ≤ y := by
  have hh := (le_div_iff₀ hε.1).mp h
  rw [neg_mul,mul_comm x] at hh
  exact ⟨(neg_le_neg (mul_le_of_le_one_left hx hε.2)).trans hh,hh⟩


/-- The rule uses the printed field of `sec:angular` with a fixed
activation threshold and any sufficiently small positive ε. -/
theorem perturbation (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ L K η : ℝ, 2 ≤ L ∧ 0 < K ∧ 0 < η ∧ ∀ ε ∈ Ioc (0:ℝ) η,
      SmallDirectional n hα (dirRule n hα (G n) (G_measurable n) ε L) K ε := by
  obtain ⟨C,η,hC,hη,h⟩ := change_bounds n hα (show (0:ℝ)<36 by norm_num)
  obtain ⟨c,M,D,hc,hM,_,ht⟩ := exact_central_bound n hα hC
  obtain ⟨L,hl⟩ := eventually_atTop.1 (ht.and (eventually_ge_atTop (2:ℝ)))
  have hL := (hl L le_rfl).2
  have hmax : 0 < max C D := hC.trans_le (le_max_left _ _)
  have hmin : 0 < min η (min 1 (c/2/M)) := by positivity
  have hz := (zStar_spec hα).1
  obtain ⟨K,hK,hk⟩ := outer_lower n hz (half_pos hc) hmax hL
  refine ⟨L,K,_,hL,hK,hmin,?_⟩
  intro ε hε'
  have hε := hε'.1
  have hε1 : ε ≤ 1 := hε'.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he' : M*ε ≤ c/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (hε'.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he : ChangeEstimate n hα (G n) ε L C :=
    h (G_measurable n) hL ⟨hε.le,hε'.2.trans (min_le_left _ _)⟩ fun t ht N hN =>
      (field_bounds n (hL.trans ht) hN).2.1.trans (field_bounds n (hL.trans ht) hN).2.2.1
  have hlow (a b : ℝ) (ha : 0 < a) (_hb : 0 ≤ b) (u : Fin (n+2) → ℝ) (hu : colSq u = 1)
      (t : ℝ) (hlt : L ≤ t) :
      -(max C D*a^2*exp (max C D*a)) ≤ response n α ε L a b u t := by
    rw [response,le_div_iff₀ hε]
    refine le_trans ?_ (exact_average_crude hα hu he hlt ha.le b)
    rw [neg_mul,neg_le_neg_iff,mul_right_comm C ε,mul_right_comm (C*_)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le))
      (exp_pos _).le (by positivity)) hε.le
  have hi (a b : ℝ) (_ : 0<a) (_ : 0≤b) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
      Integrable (fun T => response n α ε L a b u (√(colSq T))) (gaussian (b • u)) :=
    (exact_average_integral hα hu a b ε L).1.div_const ε
  have h₀ (a b : ℝ) (_ : 0<a) (_ : 0≤b) (u : Fin (n+2) → ℝ) (_ : colSq u = 1)
      (t : ℝ) (ht : t ∈ Ico (0:ℝ) L) : response n α ε L a b u t = 0 := by
    rw [response,exact_average_zero ht,zero_div]
  have hcentral (a b : ℝ) (ha : 0 < a) (_ : 0 ≤ b) (u : Fin (n+2) → ℝ)
      (hu : colSq u = 1) (t : ℝ) (hlt : L ≤ t) (hab : a ≤ 3*b) (hb : b/2 ≤ t) (ht : t ≤ 2*b) :=
    (hl t hlt).1 he hlt hε he' a b ha hab hb ht u hu
  obtain ⟨_,_,_,hpreferred⟩ := outer n hz (half_pos hc) hmax hL (response n α ε L)
    hi h₀ hlow hcentral
  have hscaled (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :=
    hk _ hi h₀ hlow hcentral a b ha hb u hu
  have hs := dirRule_signs n hα (G_measurable n) ε L (fun t _ x _ => G_odd n t x)
  refine ⟨⟨hK,he.similar (G_measurable n),fun S T => (hs S T).1,
    fun S T => (hs S T).2,?_,?_⟩,hε,?_⟩
  · intro a b ha hb u hu
    have hq := hscaled a b ha hb u hu
    simp only [response_gain hα hu] at hq
    have hcos := cosh_pos (a*zStar hα)
    exact ⟨(lower_scale (by positivity) ⟨hε,hε1⟩ hq.1).1,
      fun hab => (lower_scale (by positivity) ⟨hε,hε1⟩ (hq.2 hab)).1⟩
  · intro a ha
    obtain ⟨k,hp,hb⟩ := hpreferred a ha
    refine ⟨k*ε,mul_pos hp hε,?_⟩
    filter_upwards [hb] with b hb'
    rw [response_gain hα (Outer.axis_unit n)] at hb'
    exact (le_of_eq (by ring)).trans ((le_div_iff₀ hε).mp hb')
  intro a b ha hb u hu
  have hq := hscaled a b ha hb u hu
  simp only [response_gain hα hu] at hq
  have hcos := cosh_pos (a*zStar hα)
  exact ⟨(lower_scale (by positivity) ⟨hε,hε1⟩ hq.1).2,
    fun hab => (lower_scale (by positivity) ⟨hε,hε1⟩ (hq.2 hab)).2⟩

end CLRT.ExactFavor
