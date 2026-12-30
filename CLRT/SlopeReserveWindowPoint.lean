module
public import CLRT.SlopeReserveWindowDensity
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


def PathBound (n : ℕ) (a b t ℓ H z E R : ℝ) : Prop :=
  ∀ d ∈ band (start ℓ t), ∀ y : ℝ, |y-z| ≤ E/t^2 → ∀ s : ℝ, 0 ≤ s → s*t^2 ≤ H →
    R ≤ Reserve.pathDerivative n a (b*t) y d s

theorem Fit.cross (h : Fit n α ℓ H t z E δ) (hδ : 0 < δ) :
    ∃ w ∈ band (start ℓ t),
      new n α ℓ H t - old n α t = (newSlope H t - oldSlope n α t)*w := by
  have ht := one_pos.trans_le h.time
  have hp := (div_pos hδ (sq_pos_of_pos ht)).trans_le h.inc
  refine ⟨(new n α ℓ H t-old n α t)/(newSlope H t-oldSlope n α t),?_,?_⟩
  · rw [band,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> nlinarith only [h.bracket.1,h.bracket.2]
  rw [mul_div_cancel₀ _ hp.ne']

private theorem line_close {y₁ y₂ : ℝ} (h₁ : |y₁-z| ≤ E/t^2)
    (h₂ : |y₂-z| ≤ E/t^2) (h : y ∈ Icc y₁ y₂ ∨ y ∈ Icc y₂ y₁) :
    |y-z| ≤ E/t^2 := by
  rw [abs_le] at *
  rcases h with h|h <;> constructor <;> linarith [h.1,h.2]

theorem Fit.line_mono (h : Fit n α ℓ H t z E δ) (hz : 0 < z)
    (hw : new n α ℓ H t - old n α t = (newSlope H t - oldSlope n α t)*w)
    (ha : 0 < a) (hb : PathBound n a b t ℓ H z E R)
    {q : ℝ} (hq : q ∈ Icc (oldSlope n α t) (newSlope H t)) :
    MonotoneOn (fun d => Reserve.K n a (b*t)
      (old n α t-oldSlope n α t*w + q*(w-d)) d - R*d) (band (start ℓ t)) := by
  let f := fun d => old n α t-oldSlope n α t*w + q*(w-d)
  have hc (d) (hd : d ∈ band (start ℓ t)) : |f d-z| ≤ E/t^2 := by
    apply line_close (h.old_bound d hd) (h.new_bound d hd)
    unfold f
    rcases le_total w d with hl|hl
    · right
      constructor <;> nlinarith only [hw,
        mul_le_mul_of_nonneg_right hq.1 (sub_nonneg.mpr hl),
        mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hl)]
    left
    constructor <;> nlinarith only [hw,
      mul_le_mul_of_nonneg_right hq.1 (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hl)]
  have hf (d : ℝ) : HasDerivAt f (-q) d := by
    convert (((hasDerivAt_id' d).const_sub w).const_mul q).const_add
      (old n α t-oldSlope n α t*w) using 1
    ring
  have ht := one_pos.trans_le h.time
  have hu : q*t^2 ≤ H := (le_div_iff₀ (sq_pos_of_pos ht)).mp hq.2
  have hd' (d : ℝ) (hd : d ∈ band (start ℓ t)) :
      HasDerivAt (fun u => Reserve.K n a (b*t) (f u) u - R*u)
      (Reserve.pathDerivative n a (b*t) (f d) d q - R) d := by
    have hp : 0 < f d := by linarith only [hz,(abs_le.mp ((hc d hd).trans h.small)).1]
    simpa using! (Reserve.path_derivative n ha (b*t)
      (one_pos.trans_le (h.cal.base.trans hd.1)) hp (hf d)).sub ((hasDerivAt_id' d).const_mul R)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun d hd => (hd' d hd).continuousAt.continuousWithinAt)
    (fun d hd => (hd' d (interior_subset hd)).differentiableAt.differentiableWithinAt)
  intro d hd
  rw [(hd' d (interior_subset hd)).deriv]
  exact sub_nonneg.mpr (hb _ (interior_subset hd) _ (hc _ (interior_subset hd)) _
    (h.low.trans hq.1) hu)

theorem Fit.change_bound (h : Fit n α ℓ H t z E δ) (hz : 0 < z) (hδ : 0 < δ)
    (hw : w ∈ band (start ℓ t))
    (he : new n α ℓ H t - old n α t = (newSlope H t - oldSlope n α t)*w)
    (ha : 0 < a) (hb : PathBound n a b t ℓ H z E R) (p : ℝ × ℝ) :
    R * (change n α ℓ H L t p * (p.2-w)) ≤
      change n α ℓ H L t p * (Reserve.K n a (b*t) p.1 p.2 -
        Reserve.K n a (b*t) (old n α t-oldSlope n α t*w) w) := by
  let F := fun q => old n α t-oldSlope n α t*w + q*(w-p.2)
  have hc : Continuous F := by unfold F;fun_prop
  have h₁ : F (oldSlope n α t) = old n α t-oldSlope n α t*p.2 := by unfold F;ring
  have h₂ : F (newSlope H t) = new n α ℓ H t-newSlope H t*p.2 := by
    unfold F;nlinarith only [he]
  have hu := (div_pos hδ (sq_pos_of_pos (one_pos.trans_le h.time))).trans_le h.inc
  have hx := (sub_pos.mp hu).le
  by_cases ht : L ≤ t
  · by_cases hd : p.2 ∈ band (start ℓ t)
    · by_cases ho : p.1 ≤ old n α t-oldSlope n α t*p.2 <;>
        by_cases hn : p.1 ≤ new n α ℓ H t-newSlope H t*p.2
      · simp [change,indicator,block,ht,hd,ho,hn]
      · have hw' : w ≤ p.2 := by
          have hpos : 0 < (newSlope H t-oldSlope n α t)*(p.2-w) := by
            nlinarith only [he,ho,not_le.mp hn]
          exact (sub_pos.mp (pos_of_mul_pos_right hpos hu.le)).le
        obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc' hx hc.continuousOn
          (show p.1 ∈ Icc (F (newSlope H t)) (F (oldSlope n α t))
            from ⟨h₂.le.trans (not_le.mp hn).le,ho.trans h₁.ge⟩)
        have hh := h.line_mono hz he ha hb hq hw hd hw'
        dsimp only at hh
        unfold F at hq'
        rw [sub_self,mul_zero,add_zero,hq'] at hh
        simp [change,indicator,block,ht,hd,ho,hn]
        nlinarith only [hh]
      · have hw' : p.2 ≤ w := by
          have hpos : 0 < (newSlope H t-oldSlope n α t)*(w-p.2) := by
            nlinarith only [he,hn,not_le.mp ho]
          exact (sub_pos.mp (pos_of_mul_pos_right hpos hu.le)).le
        obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hx hc.continuousOn
          (show p.1 ∈ Icc (F (oldSlope n α t)) (F (newSlope H t))
            from ⟨h₁.le.trans (not_le.mp ho).le,hn.trans h₂.ge⟩)
        have hh := h.line_mono hz he ha hb hq hd hw hw'
        dsimp only at hh
        unfold F at hq'
        rw [sub_self,mul_zero,add_zero,hq'] at hh
        simp [change,indicator,block,ht,hd,ho,hn]
        nlinarith only [hh]
      simp [change,indicator,block,ht,hd,ho,hn]
    simp [change,indicator,block,ht,hd]
  simp [change,ht]

end CLRT.SlopeWindow

