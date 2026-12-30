module

public import CLRT.ReservePath
public import CLRT.ReserveRadial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairwise comparisons in the matched strips for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {m E y₀ y₁ d₀ d₁ : ℝ}

/-- A removed observation (y₀,d₀) and an added one (y₁,d₁) can be
joined by a decreasing affine path of the prescribed slope. -/
structure Link (z E H t y₀ d₀ y₁ d₁ : ℝ) : Prop where
  low : 0 < d₀
  gap : 1/2 ≤ d₁-d₀
  le : y₁ ≤ y₀
  pos : 0 < y₁
  min : z/2 ≤ Real.sqrt y₁
  close : z ≤ Real.sqrt y₁ + E/t
  slope : (y₀-y₁)*t^2 ≤ H*(d₁-d₀)

theorem Link.mvt (link : Link z E H t y₀ d₀ y₁ d₁)
    (n : ℕ) (ha : 0 < a) (r : ℝ) :
    ∃ m y d : ℝ, 0 ≤ m ∧ m*t^2 ≤ H ∧ y₁ ≤ y ∧ 0 < d ∧
      K n a r y₁ d₁ - K n a r y₀ d₀ = pathDerivative n a r y d m * (d₁-d₀) := by
  have hd : d₀ < d₁ := by linarith [link.gap]
  let m := (y₀-y₁)/(d₁-d₀)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr link.le) (sub_nonneg.mpr hd.le)
  have hM : m*t^2 ≤ H := by
    rw [show m = _ from rfl,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hd)]
    exact link.slope
  let f := fun u => y₁+m*(d₁-u)
  have hf (u : ℝ) : HasDerivAt f (-m) u := by
    convert (((hasDerivAt_id' u).const_sub d₁).const_mul m).const_add y₁ using 1
    ring
  have hy (u : ℝ) (hu : u ≤ d₁) : y₁ ≤ f u :=
    le_add_of_nonneg_right (mul_nonneg hm (sub_nonneg.mpr hu))
  have hg (u : ℝ) (hu : u ∈ Icc d₀ d₁) := path_derivative n ha r
    (link.low.trans_le hu.1) (link.pos.trans_le (hy u hu.2)) (hf u)
  obtain ⟨d,h,he⟩ := exists_hasDerivAt_eq_slope (fun u => K n a r (f u) u)
    (fun u => pathDerivative n a r (f u) u m) hd
    (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
    (fun u hu => hg u (Ioo_subset_Icc_self hu))
  have he₀ : f d₀ = y₀ := by
    unfold f m
    rw [div_mul_cancel₀ _ (sub_pos.mpr hd).ne']
    ring
  have he₁ : f d₁ = y₁ := by simp [f]
  rw [he₀,he₁] at he
  exact ⟨m,f d,d,hm,hM,hy d h.2.le,link.low.trans h.1,
    (eq_div_iff (sub_pos.mpr hd).ne').mp he |>.symm⟩


/-- Matched-strip gains under the sign-averaged directional likelihood. -/
theorem link_gain (n : ℕ) (hz : 0 < z) (hH : 0 < H) (hη : H < η) (hE : 0 ≤ E) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ t ≥ L, ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (η*b ≤ t ∨ 3*b ≤ a) → ∀ y₀ d₀ y₁ d₁ : ℝ, Link z E H t y₀ d₀ y₁ d₁ →
      K n a (b*t) y₀ d₀ < K n a (b*t) y₁ d₁ ∧
      (b ≤ t → a ≤ 3*b →
        c*a^2*Real.cosh (a*z)*sphereF (0:Fin (n+2)) ((b*t)^2)/(1+b*t) ≤
          K n a (b*t) y₁ d₁ - K n a (b*t) y₀ d₀) := by
  obtain ⟨δ,L,hδ,hL,hs⟩ := slope_limit hH hη (half_pos hz)
  obtain ⟨c,hc,hl⟩ := kd_shell n hz hE
  refine ⟨max L (3*z),δ*c/2,lt_max_of_lt_left hL,by positivity,?_⟩
  intro t ht a b ha hb hg y₀ d₀ y₁ d₁ h
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  have ht' := hL.trans_le ht₁
  obtain ⟨m,y,d,hm,hM,hy,hd,he⟩ := h.mvt n ha (b*t)
  have h₁ := hs _ ht₁ a b y m ha hb (h.min.trans (Real.sqrt_le_sqrt hy)) hm hM hg
  have h₂ := derivative_lower n ha (mul_nonneg hb ht'.le) (h.pos.trans_le hy) hd.le hm h₁
  have h₃ := (mul_le_mul h₂ h.gap (by norm_num) ((mul_pos hδ
    (kd_pos n ha (b*t) y hd.le)).le.trans h₂)).trans_eq he.symm
  refine ⟨sub_pos.mp ((mul_pos (mul_pos hδ (kd_pos n ha _ _ hd.le))
    (by norm_num)).trans_le h₃),?_⟩
  intro hbt hab
  have h₄ := hl a b t y d ha hb hab hbt ht₂
    (h.close.trans (add_le_add_left (Real.sqrt_le_sqrt hy) _)) hd.le
  refine le_trans ?_ h₃
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ hδ.le) (by norm_num))

end CLRT.Reserve
