module
public import CLRT.SlopeReserveWindowCal
import all CLRT.OracleCut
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


def limit (z ℓ : ℝ) := z^2*(1-ℓ^2)

theorem start_large (hℓ : ℓ ∈ Ico (0:ℝ) (1/4)) : ∀ᶠ t : ℝ in atTop, 1 ≤ start ℓ t := by
  by_cases he : ℓ = 0
  · simp [start,he]
  have hp := lt_of_le_of_ne hℓ.1 (Ne.symm he)
  filter_upwards [eventually_ge_atTop (1/ℓ)] with t ht
  rw [start,ite_eq_right he,←mul_pow]
  exact one_le_pow₀ ((div_le_iff₀ hp).mp ht |>.trans_eq (mul_comm _ _))

theorem d_offset (hd : d ∈ band (start ℓ t)) : ℓ^2*t^2 ≤ d ∧ d ≤ ℓ^2*t^2 + 2 := by
  by_cases h : ℓ = 0
  · subst ℓ
    simp [start,band] at hd
    constructor <;> linarith [hd.1,hd.2]
  simp only [start,band,ite_eq_right h,mem_Icc] at hd
  exact ⟨hd.1,by linarith only [hd.2]⟩

theorem old_bound (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hℓ : ℓ ∈ Ico (0:ℝ) (1/4)) :
    ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0<t → ∀ d ∈ band (start ℓ t),
      |old n α t-oldSlope n α t*d-limit (zStar hα) ℓ| ≤ E/t^2 := by
  obtain ⟨B,hB,hh⟩ := Oracle.cut_square_rate n hα
  let W := knownCritical n α 0
  have hw : 0 < W := FirstOrder.cutoff_positive (n+1) hα _
  refine ⟨B + W*(W+2),by positivity,?_⟩
  intro t ht d hd
  have hq : 0 < t^2 := by positivity
  have hc : 0 < old n α t := FirstOrder.cutoff_positive (n+1) hα _
  have hC : old n α t ≤ W := FirstOrder.cutoff_upper (n+1) hα _
  have h₁ : ℓ^2 ≤ 1 := by nlinarith [hℓ.1,hℓ.2]
  have h₂ : |(old n α t - zStar hα^2)*(1-ℓ^2)| ≤ B/t^2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
    apply (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans
    rw [le_div_iff₀ hq,mul_comm]
    exact hh _ hq
  have h₃ : |old n α t*(ℓ^2*old n α t-(d-ℓ^2*t^2))/(t^2+old n α t)| ≤ W*(W+2)/t^2 := by
    rw [abs_div,abs_mul,abs_of_pos hc,abs_of_pos (add_pos hq hc)]
    apply div_le_div₀ (by positivity) _ hq (le_add_of_nonneg_right hc.le)
    apply mul_le_mul hC _ (abs_nonneg _) hw.le
    obtain ⟨hlo,hhi⟩ := d_offset hd
    have h₄ := (mul_le_of_le_one_left hc.le h₁).trans hC
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi,h₄,mul_nonneg (sq_nonneg ℓ) hc.le,hw]
  rw [limit,oldSlope,show old n α t-old n α t/(t^2+old n α t)*d-zStar hα^2*(1-ℓ^2) =
    (old n α t-zStar hα^2)*(1-ℓ^2) +
      old n α t*(ℓ^2*old n α t-(d-ℓ^2*t^2))/(t^2+old n α t) by field_simp; ring,
      add_div]
  exact (abs_add_le _ _).trans (add_le_add h₂ h₃)

structure Fit (n : ℕ) (α ℓ H t z E δ : ℝ) : Prop where
  time : 1 ≤ t
  low : 0 ≤ oldSlope n α t
  inc : δ/t^2 ≤ newSlope H t - oldSlope n α t
  cal : Calibrated n (start ℓ t) (target n α ℓ t) (newSlope H t) (new n α ℓ H t)
  bracket : new n α ℓ H t ∈ Icc
    (old n α t + (newSlope H t-oldSlope n α t)*start ℓ t)
    (old n α t + (newSlope H t-oldSlope n α t)*(start ℓ t+1))
  old_bound : ∀ d ∈ band (start ℓ t),
    |old n α t-oldSlope n α t*d-z| ≤ E/t^2
  new_bound : ∀ d ∈ band (start ℓ t),
    |new n α ℓ H t-newSlope H t*d-z| ≤ E/t^2
  small : E/t^2 ≤ z/2

variable {E δ : ℝ}

theorem geometry (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hℓ : ℓ ∈ Ico (0:ℝ) (1/4))
    (hH : zStar hα^2 < H) : ∃ E δ : ℝ, 0 < E ∧ 0 < δ ∧
      ∀ᶠ t : ℝ in atTop, Fit n α ℓ H t (limit (zStar hα) ℓ) E δ := by
  obtain ⟨B,hB,hb⟩ := old_bound n hα hℓ
  let z := limit (zStar hα) ℓ
  let δ := (H-zStar hα^2)/2
  have hz : 0 < z := mul_pos (sq_pos_of_pos (zStar_spec hα).1)
    (by nlinarith only [hℓ.1,hℓ.2] : 0 < 1-ℓ^2)
  have hδ : 0 < δ := half_pos (sub_pos.mpr hH)
  have hp : 0 < H := (sq_nonneg _).trans_lt hH
  have hu := ((FirstOrder.cutoff_limit (n+1) hα).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))).eventually
    (gt_mem_nhds (show zStar hα^2 < H-δ by unfold δ;linarith))
  have hv := ((tendsto_const_nhds (x:=B+H)).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0))).eventually (gt_mem_nhds (half_pos hz))
  refine ⟨B+H,δ,by positivity,hδ,?_⟩
  filter_upwards [start_large hℓ,hu,hv,eventually_ge_atTop (1:ℝ)] with t hl h₁ h₂ ht
  change old n α t < H-δ at h₁
  change (B+H)/t^2 < z/2 at h₂
  have ht' := one_pos.trans_le ht
  have hq : 0<t^2 := by positivity
  have hc : 0 < old n α t := FirstOrder.cutoff_positive (n+1) hα _
  have hs : 0 ≤ oldSlope n α t := by unfold oldSlope; positivity
  have hd : δ/t^2 ≤ newSlope H t - oldSlope n α t := by
    rw [le_sub_comm,newSlope,← sub_div]
    exact div_le_div₀ (by linarith) h₁.le hq (le_add_of_nonneg_right hc.le)
  have hsu := sub_nonneg.mp ((div_pos hδ hq).le.trans hd)
  have ha (d) (hu : d ∈ band (start ℓ t)) :
      newSlope H t-oldSlope n α t < old n α t-oldSlope n α t*d := by
    rw [add_div] at h₂
    unfold newSlope
    have hx : -(B/t^2) ≤ old n α t - oldSlope n α t*d-z :=
      (abs_le.mp (hb t ht' d hu)).1
    linarith
  have hpre : Calibrated n (start ℓ t) (target n α ℓ t) (oldSlope n α t) (old n α t) :=
    ⟨hl,rfl,fun d hm => (sub_nonneg.mpr hsu).trans_lt (ha d hm)⟩
  obtain ⟨hcal,hg⟩ := hpre.shift hsu ha
  refine ⟨ht,hs,hd,hcal,hg,fun d hm => (hb t ht' d hm).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hp.le) hq.le),?_,h₂.le⟩
  intro d hm
  let Δ := newSlope H t-oldSlope n α t
  have hsmall : Δ ≤ H/t^2 := sub_le_self _ hs
  have hshift : |(new n α ℓ H t-newSlope H t*d)-(old n α t-oldSlope n α t*d)| ≤ Δ := by
    have h₃ := mul_le_mul_of_nonneg_left hm.1 (show 0 ≤ Δ from sub_nonneg.mpr hsu)
    have h₄ := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ Δ from sub_nonneg.mpr hsu)
    change new n α ℓ H t ∈ Icc (old n α t+Δ*start ℓ t) (old n α t+Δ*(start ℓ t+1)) at hg
    unfold Δ at *
    rw [abs_le]
    constructor <;> linarith only [hg.1,hg.2,h₃,h₄]
  rw [add_comm B H,add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add (hshift.trans hsmall) (hb t ht' d hm))

end CLRT.SlopeWindow

