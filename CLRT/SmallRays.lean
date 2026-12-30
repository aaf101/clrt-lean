module

public import CLRT.VanishingScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
namespace CLRT.Scale

variable {n : ℕ} {τ : ℝ} {C : ℝ → ℝ} {μ : ℕ → FinitePrior Alt} {A : ℕ → ℝ}

/-- Evaluate `eq:tiny` on every angular ray in Appendix D.1, including
the origin. The displaced argument is X, not q. -/
theorem Tiny.ray (h : Tiny n C μ A) (ha : Tendsto A atTop atTop)
    (hc : ∀ᶠ x in atTop, 0 < C x) (hτ : 0 < τ) (s : ℝ) :
    Tendsto (fun j =>
      let c := C (A j^2 - τ*s^2)
      Tavg (0 : Fin (n+2)) (A j) (μ j) (↑(τ*s^2)/(A j:ℂ)^2) c
        (↑(Real.sqrt (τ*c)*s)/(A j:ℂ))) atTop (𝓝 0) := by
  obtain ⟨r,δ,hr,hd,hb⟩ := h
  have ha' : Tendsto (fun j => A j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ha
  have hx : Tendsto (fun j => A j ^ 2 - τ*s^2) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ ha'
  have hw : Tendsto (fun j => τ*s^2 / A j ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha'
  have ht : Tendsto (fun j => Real.exp (-δ * A j ^ 2)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ha'.const_mul_atTop hd))
  apply squeeze_zero_norm' _ ht
  filter_upwards [hb,ha.eventually (eventually_gt_atTop 0),hx.eventually hc,
    hw.eventually (gt_mem_nhds hr)] with j hj hA hC hwr
  let c := C (A j ^ 2 - τ*s^2)
  have hf := hj (τ*s^2 / A j ^ 2) ⟨by positivity,hwr.le⟩
  dsimp only at hf ⊢
  rw [show A j^2 * (1 - τ*s^2 / A j ^ 2) = A j^2 - τ*s^2 by field_simp] at hf
  have he : (Real.sqrt (τ*c)*s/A j)^2 = τ*s^2 / A j^2*c := by
    rw [div_pow,mul_pow,Real.sq_sqrt (mul_pos hτ hC).le]
    ring
  simpa only [Complex.ofReal_div,Complex.ofReal_pow] using hf _ he

end CLRT.Scale
