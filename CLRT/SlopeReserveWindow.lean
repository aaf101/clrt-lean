module
public import CLRT.SlopeReserveWindowMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slope recalibration for the fixed interval in `sec:invariant` and moving interval in
`sec:angular`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace CLRT.SlopeWindow
open FirstOrder
open CalDerivative (density)
open SlopeReserve (cdf cdf_cont cdf_strict cdf_mono weight)
open Reserve (ydLaw)

variable {n : ℕ} {s u A B m y d a b α t L H c C z l ℓ η r : ℝ}


variable {δ E : ℝ} {p : ℝ × ℝ}

variable {w R : ℝ}


theorem limit_pos (hz : 0 < z) (hℓ : ℓ ∈ Ico (0:ℝ) (1/4)) : 0 < limit z ℓ :=
  mul_pos (sq_pos_of_pos hz) (by nlinarith only [hℓ.1,hℓ.2] : 0 < 1-ℓ^2)

theorem kd_lower (n : ℕ) (ha : 0 < a) (r y : ℝ) (hd : 0 ≤ d) :
    a^2*(sphereF (0 : Fin (n+2+2)) 0 + sphereF (0 : Fin (n+2+2)) 0) /
      (4*((n:ℝ)+2)) ≤ Reserve.kd n a r y d := by
  unfold Reserve.kd
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (sphereF_monotone _ ?_) (sphereF_monotone _ ?_)) (sq_nonneg a)) (by positivity)
  all_goals positivity

theorem localized_bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hℓ : ℓ ∈ Ico (0:ℝ) (1/4)) (hH : zStar hα^2 < H) (hη : H < η) :
    ∃ E δ k : ℝ, 0 < E ∧ 0 < δ ∧ 0 < k ∧ ∀ᶠ L : ℝ in atTop,
      (∀ t ≥ L, Fit n α ℓ H t (limit (zStar hα) ℓ) E δ) ∧
      ∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → (η*b ≤ t ∨ 3*b ≤ a) →
        ∀ l : ℝ, 0 ≤ l →
        (∀ d ∈ band (start ℓ t), ∀ y : ℝ, |y-limit (zStar hα) ℓ| ≤ E/t^2 →
          l ≤ Reserve.kd n a (b*t) y d) →
        k * (chiSqLaw (n+1)).real (band (start ℓ t)) * l /
          (t^2*sphereF (0:Fin (n+2)) ((b*t)^2)) ≤ conditional n α ℓ H L a b t := by
  have hz := limit_pos (zStar_spec hα).1 hℓ
  obtain ⟨E,δ,hE,hδ,he⟩ := geometry n hα hℓ hH
  obtain ⟨k,hk,hg⟩ := gain_lower n hz hδ
  obtain ⟨θ,T,hθ,hT,ht⟩ := Reserve.slope_limit ((sq_nonneg _).trans_lt hH)
    hη (sqrt_pos.mpr (half_pos hz))
  obtain ⟨T',h₁⟩ := eventually_atTop.mp he
  refine ⟨E,δ,k*θ,hE,hδ,mul_pos hk hθ,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop T'] with L hL hL'
  refine ⟨fun t h => h₁ _ (hL'.trans h),?_⟩
  intro t h a b ha hb hb' l hl hkd
  have hm := h₁ t (hL'.trans h)
  have hp : PathBound n a b t ℓ H (limit (zStar hα) ℓ) E (θ*l) := by
    intro d hd y hy s hs hs'
    have hy' := (hm.close hy).1
    have h₂ := ht t (hL.trans h) a b y s ha hb (sqrt_le_sqrt hy') hs hs' hb'
    exact (mul_le_mul_of_nonneg_left (hkd d hd y hy) hθ.le).trans
      (Reserve.derivative_lower n ha (mul_nonneg hb (hT.trans_le (hL.trans h)).le)
        ((half_pos hz).trans_le hy') (zero_le_one.trans (hm.cal.base.trans hd.1)) hs h₂)
  exact (le_of_eq (by ring)).trans (hg _ _ _ _ _ _ _ _ _ hm h ha (mul_nonneg hθ.le hl) hp)

/-- The positive slope gain on the favorable shells of `sec:invariant`
and the translated residual windows of `sec:angular`. -/
theorem bounds (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hℓ : ℓ ∈ Ico (0:ℝ) (1/4)) (hH : zStar hα^2 < H) (hη : H < η) :
    ∃ E δ k : ℝ, 0 < E ∧ 0 < δ ∧ 0 < k ∧ ∀ᶠ L : ℝ in atTop,
      (∀ t ≥ L, Fit n α ℓ H t (limit (zStar hα) ℓ) E δ) ∧
      ∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b → (η*b ≤ t ∨ 3*b ≤ a) →
        0 < conditional n α ℓ H L a b t ∧
        ∀ l : ℝ, 0 ≤ l →
        (∀ d ∈ band (start ℓ t), ∀ y ∈ Icc (limit (zStar hα) ℓ/2)
          (2*limit (zStar hα) ℓ), l ≤ Reserve.kd n a (b*t) y d) →
        k * (chiSqLaw (n+1)).real (band (start ℓ t)) * l /
          (t^2*sphereF (0:Fin (n+2)) ((b*t)^2)) ≤ conditional n α ℓ H L a b t := by
  obtain ⟨E,δ,k,hE,hδ,hk,he⟩ := localized_bounds n hα hℓ hH hη
  refine ⟨E,δ,k,hE,hδ,hk,?_⟩
  filter_upwards [he] with L hL
  refine ⟨hL.1,?_⟩
  intro t ht a b ha hb h
  have hf := hL.1 t ht
  have hx := hL.2 t ht a b ha hb h
  refine ⟨?_,fun l hl hg => hx l hl fun d hd y hy => hg d hd y (hf.close hy)⟩
  have hq := band_pos n hf.cal.base
  have ht' := one_pos.trans_le hf.time
  have hs := sphereF_pos (0:Fin (n+2)) (sq_nonneg (b*t))
  have hs' := sphereF_pos (0:Fin (n+2+2)) (le_refl (0:ℝ))
  have hl : 0 < a^2 * (sphereF (0:Fin (n+2+2)) 0 + sphereF (0:Fin (n+2+2)) 0) /
      (4*((n:ℝ)+2)) := by positivity
  exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos hk hq) hl) (mul_pos (sq_pos_of_pos ht') hs))
    (hx _ hl.le (fun d hd y _ => kd_lower n ha _ _ (zero_le_one.trans (hf.cal.base.trans hd.1))))

end CLRT.SlopeWindow

