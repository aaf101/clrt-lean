module

public import CLRT.MovingReserveBounds
public import CLRT.ReserveLikelihood
public import CLRT.HighRateDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional bounds and validity for the matched strips for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Conditional
open Reserve (meanPower_difference)

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

/-- For every sufficiently high activation threshold, the same strip
width yields strict improvement on the good cones, a quantitative shell
bound and a quadratic loss envelope elsewhere. -/
theorem conditional_bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (ht : alphaZero < α) (hD : 0 < D) :
    ∃ ε η c M : ℝ, η ∈ Ioc (0:ℝ) (1/2) ∧ 0 < c ∧ 0 < M ∧
      ∀ᶠ L : ℝ in atTop, ∃ hL : Active D L,
        CondSimilar α (asTest (rule n hα ε hL) (n+2)) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b → ((1-η)*b ≤ t ∨ 3*b≤a) →
          0 < conditional n α ε D L a b t) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b → b≤t → 3*b≤a →
          c*a^2*Real.exp (9/10*D*a-(2*D+4)*t) ≤ conditional n α ε D L a b t) ∧
        (∀ t ≥ L, ∀ a b : ℝ, 0<a → 0≤b →
          -(M*a^2*Real.exp (η^2/64*a^2+M*t)) ≤ conditional n α ε D L a b t) := by
  have hz := (zStar_spec hα).1
  obtain ⟨H,hH,hH'⟩ := exists_between ((threshold_regimes hα).2.2.mp ht)
  have hH₀ := lt_trans (sq_pos_of_pos hz) hH
  let η := (1-H)/2
  have hη : η ∈ Ioc (0:ℝ) (1/2) := ⟨half_pos (sub_pos.mpr hH'), by unfold η; linarith⟩
  have hη' : H < 1-η := by unfold η; linarith
  obtain ⟨ε,c,C,B,hε,_,hC,hB,hgeo⟩ := geometry n hα hH hD
  obtain ⟨T,hT⟩ := eventually_atTop.mp hgeo
  obtain ⟨R,k,_,hk,hg⟩ := link_gain (E:=0) n (half_pos hz) hH₀ hη' hD
  obtain ⟨k',hk',hlow⟩ := lower_envelope hε hk n D
  obtain ⟨M,hM,hup⟩ := loss_envelope hC hD hη.1
  refine ⟨ε,η,k',M,hη,hk',hM,?_⟩
  filter_upwards [eventually_active hD,eventually_ge_atTop T,eventually_ge_atTop R]
    with L hL hLT hLR
  refine ⟨hL,rule_similar n hα hL (fun t ht => (hT t (hLT.trans ht)).2.1),?_,?_,?_⟩
  · intro t ht a b ha hb h
    obtain ⟨hR,hm,hpair⟩ := hT t (hLT.trans ht)
    refine hm.strict hα hR hB hε ha.le b ht (by linarith [(hL _ ht).1]) ?_
    intro p hp u hu
    exact (hg t (hLR.trans ht) a b ha hb h _ _ _ _ (hpair p hp u hu) (removed_d hp).1).1
  · intro t ht a b ha hb hbt hab
    obtain ⟨hR,hm,hpair⟩ := hT t (hLT.trans ht)
    have ht' : 0 < t := by linarith [(hL _ ht).1]
    have hl := hm.lower hα hR hB hε ha.le b ht ht' (fun p hp u hu =>
      (hg t (hLR.trans ht) a b ha hb (Or.inr hab) _ _ _ _ (hpair p hp u hu)
        (removed_d hp).1).2 hab)
    rw [(hm.masses hα hR).1] at hl
    refine le_trans (hlow _ _ _ ht' hR hb hbt) (le_trans ?_ hl)
    have hf := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
    exact le_of_eq (by
      field_simp
      rw [mul_comm (t^2),← mul_pow,mul_div_cancel_right₀ _ hf.ne'])
  · intro t ht a b ha _
    obtain ⟨hR,hm,_⟩ := hT t (hLT.trans ht)
    exact (neg_le_neg (hup _ (by linarith [(hL _ ht).1]) hR a)).trans
      (hm.loss hα hR hB hε ha.le b ht (by linarith [(hL _ ht).1]))

theorem conditional_integrable (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (hL : Active D L) (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    Integrable (fun T => conditional n α ε D L a b (Real.sqrt (colSq T)))
      (gaussian (b • u)) :=
  (meanPower_difference (change_measurable n hα ε D L) (rule_eq n hα ε hL) a b hu).1

theorem power_formula (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ε : ℝ) (hL : Active D L) (a b : ℝ) (u : Fin (n+2) → ℝ) (hu : colSq u = 1) :
    meanPower (rule n hα ε hL) a b u - meanPower (knownRule n hα) a b u =
      Real.exp (-(a^2)/2) * ∫ T, conditional n α ε D L a b (Real.sqrt (colSq T))
        ∂gaussian (b • u) :=
  (meanPower_difference (change_measurable n hα ε D L) (rule_eq n hα ε hL) a b hu).2

end CLRT.MovingReserve

