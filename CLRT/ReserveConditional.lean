module

public import CLRT.ReserveIntegral
public import CLRT.ReserveLikelihood
public import CLRT.HighRateDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional bounds and validity for the matched strips for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve
open Conditional

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {α ε L q δ c C B : ℝ}

variable {E : ℝ} {p u : ℝ × ℝ}

/-- For every sufficiently high activation threshold, the same strip
width yields strict improvement on the good cones, a quantitative shell
bound and a quadratic loss envelope elsewhere. -/
theorem conditional_bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) :
    ∃ ε η c M : ℝ, η ∈ Ioc (0:ℝ) (1/2) ∧ 0 < c ∧ 0 < M ∧
      ∀ᶠ L : ℝ in atTop, ∃ hL : 2 ≤ L,
        CondSimilar α (asTest (rule n hα ε hL) (n+2)) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b → ((1-η)*b ≤ t ∨ 3*b≤a) →
          0 < conditional n α ε L a b t) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b → b≤t → a≤3*b →
          c*a^2*Real.cosh (a*zStar hα)/(t^2*(1+b*t)) ≤ conditional n α ε L a b t) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b →
          -(M*a^2*Real.exp (M*a)) ≤ conditional n α ε L a b t) := by
  have hz := (zStar_spec hα).1
  obtain ⟨H,hH,hH'⟩ := exists_between ((threshold_regimes hα).2.2.mp ht)
  have hH₀ := lt_trans (sq_pos_of_pos hz) hH
  let η := (1-H)/2
  have hη : η ∈ Ioc (0:ℝ) (1/2) := ⟨half_pos (sub_pos.mpr hH'), by unfold η; linarith⟩
  have hη' : H < 1-η := by unfold η; linarith
  obtain ⟨ε,c,C,B,E,hε,hc,_,hB,hE,hgeo⟩ := geometry n hα hH
  obtain ⟨T,hT⟩ := eventually_atTop.mp hgeo
  obtain ⟨R,k,_,hk,hg⟩ := link_gain n hz hH₀ hη' hE.le
  refine ⟨ε,η,mass n ε*k,tailConst C,hη,mul_pos (mass_pos n hε) hk,tailConst_pos _,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop T,eventually_ge_atTop R]
    with L hL hLT hLR
  refine ⟨hL,rule_similar n hα hL (fun t ht => (hT t (hLT.trans ht)).1),?_,?_,?_⟩
  · intro t ht a b ha hb h
    obtain ⟨hm,hpair⟩ := hT t (hLT.trans ht)
    refine hm.strict hα hc hB hε ha.le b ht (by linarith) ?_
    intro p hp u hu
    exact (hg t (hLR.trans ht) a b ha hb h _ _ _ _ (hpair p hp u hu)).1
  · intro t ht a b ha hb hbt hab
    obtain ⟨hm,hpair⟩ := hT t (hLT.trans ht)
    have hgood : (1-η)*b ≤ t := (mul_le_of_le_one_left hb (by linarith [hη.1])).trans hbt
    have hl := hm.lower hα hc hB hε ha.le b ht (by linarith) (fun p hp u hu =>
      (hg t (hLR.trans ht) a b ha hb (Or.inl hgood) _ _ _ _ (hpair p hp u hu)).2 hbt hab)
    rw [(hm.masses hα).1] at hl
    refine le_trans ?_ hl
    have hf := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
    have ht' : 0 < t := by linarith
    exact le_of_eq (by
      field_simp
      rw [mul_comm (t^2),← mul_pow,mul_div_cancel_right₀ _ hf.ne'])
  · intro t ht a b ha _
    exact (hT t (hLT.trans ht)).1.loss hα hc hB hε ha.le b ht (by linarith)

theorem conditional_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (hL : 2 ≤ L) (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    Integrable (fun T => conditional n α ε L a b (Real.sqrt (colSq T)))
      (gaussian (b • u)) :=
  (meanPower_difference (change_measurable n hα ε L) (rule_eq n hα ε hL) a b hu).1

theorem power_formula (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (hL : 2 ≤ L) (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    meanPower (rule n hα ε hL) a b u - meanPower (knownRule n hα) a b u =
      Real.exp (-(a^2)/2) * ∫ T, conditional n α ε L a b (Real.sqrt (colSq T))
        ∂gaussian (b • u) :=
  (meanPower_difference (change_measurable n hα ε L) (rule_eq n hα ε hL) a b hu).2

end CLRT.Reserve
