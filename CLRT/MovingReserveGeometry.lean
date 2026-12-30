module

public import CLRT.MovingReserveStrips
public import CLRT.RateThreshold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform slope and localization for the matched strips for the moving invariant comparison in `sec:angular`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.MovingReserve
open Swap
open Reserve (Y ydLaw Link)

variable {n k : ℕ} {a r y d b t H η z D Q v : ℝ}

variable {α ε L q δ c C B : ℝ}

variable {p u : ℝ × ℝ}

theorem boundary_mem (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) 
    (ht : 1 ≤ t) (ht' : 2*(D+1) ≤ t) (hR : 1 ≤ D*t) (hd : d ∈ Icc (D*t) (D*t+1)) :
    Y n α t d ∈ Icc (zStar hα^2 / 2) (knownCritical n α 0) := by
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have h : zStar hα ^ 2 < knownCritical n α (t^2) :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right _ _) hz
      (FirstOrder.zStar_cdf hα)).1
  have hc := hz.trans h
  have hp : 0 < t^2 + knownCritical n α (t^2) := by positivity
  have h₁ : 0 ≤ d/(t^2 + knownCritical n α (t^2)) :=
    div_nonneg (zero_le_one.trans (hR.trans hd.1)) hp.le
  have h₂ : d/(t^2 + knownCritical n α (t^2)) ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith only [hc,ht,hd.2,mul_le_mul_of_nonneg_right ht' (zero_le_one.trans ht)]
  constructor
  · unfold Y Rates.boundary
    linarith only [h,mul_le_mul_of_nonneg_left h₂ hc.le]
  · exact (mul_le_of_le_one_right hc.le (sub_le_self _ h₁)).trans
      (FirstOrder.cutoff_upper (n+1) hα (t^2))

theorem Matched.support (h : Matched n α ε D c C B t) (hR : 1 ≤ D*t)
    (hB : 0 < B) (hε : 0 < ε) (hp : p ∈ removed n α ε D t ∪ added n α ε D t) :
    p.2 ∈ Icc (D*t) (D*t+1) ∧ c/2 ≤ p.1 ∧ p.1 ≤ 2*C ∧ |p.1 - Y n α t p.2| * t^2 ≤ B*ε := by
  have h₁ : ∃ m ∈ Ioc (0:ℝ) 1, p.2 ∈ Icc (D*t) (D*t+1) ∧
      p.1 ∈ leftStrip (Y n α t p.2) (ε*m/t^2) ∪ rightStrip (Y n α t p.2) (ε*m/t^2) := by
    rcases hp with h|h
    · exact ⟨_,bandMass_mem n hR (by norm_num),removed_d h,Or.inr h.2⟩
    · exact ⟨_,bandMass_mem n hR le_rfl,added_d h,Or.inl h.2⟩
  obtain ⟨m,hm,hd,hy⟩ := h₁
  obtain ⟨hy',hb⟩ := (h _ hd _ hm).localization hy
  refine ⟨hd,hy'.1,hy'.2,?_⟩
  rcases (sq_nonneg t).eq_or_lt with ht|ht
  · rw [← ht,mul_zero];positivity
  rw [← le_div_iff₀ ht,mul_div_assoc]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hε.le hm.2) ht.le

private theorem boundary_gap (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (t d₀ d₁ : ℝ)
    (hd : d₀ ≤ d₁) :
    0 ≤ Y n α t d₀ - Y n α t d₁ ∧
    (Y n α t d₀ - Y n α t d₁)*t^2 ≤ knownCritical n α (t^2)*(d₁-d₀) := by
  have hc : 0 < knownCritical n α (t^2) := FirstOrder.cutoff_positive (n+1) hα _
  have he : Y n α t d₀ - Y n α t d₁ =
      knownCritical n α (t^2)*(d₁-d₀)/(t^2+knownCritical n α (t^2)) := by
    unfold Y Rates.boundary
    ring
  rw [he]
  have hs := sub_nonneg.mpr hd
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le) (by positivity)

theorem Matched.link (h : Matched n α ε D c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : c = zStar hα^2 / 2) (hB : 0 < B) (hε : 0 < ε) (hR : 1 ≤ D*t)
    (hm : knownCritical n α (t^2) + 4*B*ε ≤ H)
    (hp : p ∈ removed n α ε D t) (hu : u ∈ added n α ε D t) :
    Link (zStar hα/2) 0 H t p.1 p.2 u.1 u.2 := by
  obtain ⟨hd,_,_,hb⟩ := h.support hR hB hε (Or.inl hp)
  obtain ⟨he,hy,_,hb'⟩ := h.support hR hB hε (Or.inr hu)
  have hz := (zStar_spec hα).1
  have hc' : 0 < c := by rw [hc];positivity
  have hlow : zStar hα/2 ≤ Real.sqrt u.1 := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hy,hc]
  have hgap : 1/2 ≤ u.2 - p.2 := by linarith [hp.1.2,hu.1.1]
  obtain ⟨h₃,h₄⟩ := boundary_gap n hα t p.2 u.2 (by linarith)
  have hle := (added_le hu (hc'.le.trans (h _ he _ (bandMass_mem n hR le_rfl)).cutoff.1)).trans
    ((sub_nonneg.mp h₃).trans (removed_gt hp).le)
  refine ⟨zero_lt_one.trans_le (hR.trans hd.1),hgap,hle,(half_pos hc').trans_le hy,
    by linarith, by simpa using hlow,?_⟩
  have hs : 0 ≤ H-knownCritical n α (t^2) := by linarith [mul_pos hB hε]
  linarith only [h₄,hb,hb',hm,mul_le_mul_of_nonneg_left hgap hs,
    mul_le_mul_of_nonneg_right (le_abs_self (p.1-Y n α t p.2)) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (neg_le_abs (u.1-Y n α t u.2)) (sq_nonneg t)]

theorem geometry (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hH : zStar hα^2 < H) (hD : 0 < D) :
    ∃ ε c C B : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 0 < B ∧
      ∀ᶠ t : ℝ in atTop, 1 ≤ D*t ∧ Matched n α ε D c C B t ∧
        ∀ p ∈ removed n α ε D t, ∀ u ∈ added n α ε D t,
          Link (zStar hα/2) 0 H t p.1 p.2 u.1 u.2 := by
  let c := zStar hα^2 / 2
  let C := knownCritical n α 0
  have hz := sq_pos_of_pos (zStar_spec hα).1
  have hc : 0 < c := by unfold c;positivity
  have hC : c ≤ C := by
    have h : zStar hα^2 < knownCritical n α 0 :=
      (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right _ _) hz
        (FirstOrder.zStar_cdf hα)).1
    unfold c C
    linarith
  obtain ⟨δ,B,hδ,hB,h⟩ := strips_uniform hc hC
  let ε := min δ ((H-zStar hα^2)/(8*B))
  have hε : 0 < ε := lt_min hδ (div_pos (sub_pos.mpr hH) (by positivity))
  have hε' : ε*(8*B) ≤ H-zStar hα^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hq : Tendsto (knownCritical n α) atTop (𝓝 (zStar hα^2)) :=
    FirstOrder.cutoff_limit (n+1) hα
  have hlim := (hq.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).eventually
    (gt_mem_nhds (show zStar hα^2 < H-4*B*ε by linarith))
  refine ⟨ε,c,C,B,hε,hc,hc.trans_le hC,hB,?_⟩
  filter_upwards [hlim,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*(D+1)),
    eventually_ge_atTop (1/D)] with t ht ht₂ ht' ht''
  change knownCritical n α (t^2) < H-4*B*ε at ht
  have hR : 1 ≤ D*t := by rw [mul_comm];exact (div_le_iff₀ hD).mp ht''
  have hp : 4 ≤ t^2 := by nlinarith
  have hm : Matched n α ε D c C B t := by
    intro d hd m hm
    apply h _ (boundary_mem n hα (by linarith) ht' hR hd)
    refine ⟨div_nonneg (mul_nonneg hε.le hm.1.le) (sq_nonneg _),?_⟩
    rw [div_le_iff₀ (by linarith : 0<t^2)]
    exact (mul_le_of_le_one_right hε.le hm.2).trans ((min_le_left _ _).trans
      (le_mul_of_one_le_right hδ.le (by linarith)))
  exact ⟨hR,hm,fun _ h₁ _ h₂ => hm.link hα rfl hB hε hR (by linarith) h₁ h₂⟩

end CLRT.MovingReserve
