module

public import CLRT.ReserveRule
public import CLRT.RateThreshold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform slope and localization for the matched strips for the invariant comparison in `sec:invariant`. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace CLRT.Reserve
open Swap

variable {n k : ℕ} {a r y d b t H η z : ℝ}

variable {α ε L q δ c C B : ℝ}

variable {E : ℝ} {p u : ℝ × ℝ}

theorem Matched.support (h : Matched n α ε c C B t) (hc : 0 < c)
    (hB : 0 < B) (hε : 0 < ε) (hp : p ∈ removed n α ε t ∪ added n α ε t) :
    p.2 ∈ Icc 1 2 ∧ 0 < p.1 ∧ p.1 ≤ 2*C ∧ |p.1 - Y n α t p.2| * t^2 ≤ B*ε := by
  have h₁ : ∃ m ∈ Ioc (0:ℝ) 1, p.2 ∈ Icc 1 2 ∧
      p.1 ∈ leftStrip (Y n α t p.2) (ε*m/t^2) ∪ rightStrip (Y n α t p.2) (ε*m/t^2) := by
    rcases hp with h|h
    · exact ⟨_,mhi_mem n,removed_d h,Or.inr h.2⟩
    · exact ⟨_,mlo_mem n,added_d h,Or.inl h.2⟩
  obtain ⟨m,hm,hd,hy⟩ := h₁
  obtain ⟨hy',hb⟩ := (h _ hd _ hm).localization hy
  refine ⟨hd,(half_pos hc).trans_le hy'.1,hy'.2,?_⟩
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

private theorem boundary_lower (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (ht : 1 ≤ t) (hp : p.2 ∈ Icc 1 2) (hy : 0 < p.1)
    (hb : |p.1 - Y n α t p.2| * t^2 ≤ B*ε) (hE : 0 < E)
    (hE' : 2*knownCritical n α 0 + B*ε ≤ E*zStar hα) :
    zStar hα ≤ Real.sqrt p.1 + E/t := by
  have hz := (zStar_spec hα).1
  have hc : zStar hα ^ 2 < knownCritical n α (t^2) :=
    (Calibration.cutoff_bounds (chiCalibration n) hα (le_max_right _ _) (sq_pos_of_pos hz)
      (FirstOrder.zStar_cdf hα)).1
  have h₁ := (boundary_gap n hα t 0 p.2 (zero_le_one.trans hp.1)).2
  rw [show Y n α t 0 = knownCritical n α (t^2) by simp [Y,Rates.boundary],sub_zero] at h₁
  have h₂ := mul_le_mul (FirstOrder.cutoff_upper (n+1) hα (t^2)) hp.2
    (zero_le_one.trans hp.1) (FirstOrder.cutoff_positive (n+1) hα _).le
  have h₃ : (zStar hα^2-p.1)*t^2 ≤ E*zStar hα := by
    change knownCritical n α (t^2)*p.2 ≤ knownCritical n α 0*2 at h₂
    linarith only [h₁,h₂,hE',hb,mul_le_mul_of_nonneg_right hc.le (sq_nonneg t),
      mul_le_mul_of_nonneg_right (neg_le_abs (p.1-Y n α t p.2)) (sq_nonneg t)]
  have ht' : 0 < t := by linarith
  rcases le_total (zStar hα) (Real.sqrt p.1) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  apply le_of_mul_le_mul_right _ hz
  have hu := mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg p.1)
  have hv : (zStar hα-Real.sqrt p.1)*zStar hα ≤ zStar hα^2-p.1 := by
    nlinarith only [hu,Real.sq_sqrt hy.le]
  linarith only [h₃,mul_le_mul_of_nonneg_right hv (sq_nonneg t),
    mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) (mul_nonneg (sub_nonneg.mpr h) hz.le)]


theorem Matched.link (h : Matched n α ε c C B t) (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hB : 0 < B) (hε : 0 < ε) (hE : 0 < E)
    (hE' : 2*knownCritical n α 0 + B*ε ≤ E*zStar hα)
    (ht : 1 ≤ t) (ht' : 2*E/zStar hα ≤ t)
    (hm : knownCritical n α (t^2) + 4*B*ε ≤ H)
    (hp : p ∈ removed n α ε t) (hu : u ∈ added n α ε t) :
    Link (zStar hα) E H t p.1 p.2 u.1 u.2 := by
  obtain ⟨hd,_,_,hb⟩ := h.support hc hB hε (Or.inl hp)
  obtain ⟨he,hy,_,hb'⟩ := h.support hc hB hε (Or.inr hu)
  have hlow := boundary_lower n hα ht he hy hb' hE hE'
  have h₁ : p.2 ≤ 5/4 := hp.1.2
  have h₂ : 7/4 ≤ u.2 := hu.1.1
  have hgap : 1/2 ≤ u.2 - p.2 := by linarith
  obtain ⟨h₃,h₄⟩ := boundary_gap n hα t p.2 u.2 (by linarith)
  have hle := (added_le hu (hc.le.trans (h _ he _ (mlo_mem n)).cutoff.1)).trans
    ((sub_nonneg.mp h₃).trans (removed_gt hp).le)
  refine ⟨zero_lt_one.trans_le hd.1,hgap,hle,hy,?_,hlow,?_⟩
  · rw [div_le_iff₀ (zStar_spec hα).1] at ht'
    have h₅ : E/t ≤ zStar hα/2 := by rw [div_le_iff₀ (by linarith : 0<t)];linarith
    linarith
  · have hs : 0 ≤ H-knownCritical n α (t^2) := by linarith [mul_pos hB hε]
    linarith only [h₄,hb,hb',hm,mul_le_mul_of_nonneg_left hgap hs,
      mul_le_mul_of_nonneg_right (le_abs_self (p.1-Y n α t p.2)) (sq_nonneg t),
      mul_le_mul_of_nonneg_right (neg_le_abs (u.1-Y n α t u.2)) (sq_nonneg t)]

/-- The two strips remain uniformly close to the CLRT boundary and
all pairs have common slope bound H/t² for all large t. -/
theorem geometry (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hH : zStar hα^2 < H) :
    ∃ ε c C B E : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 0 < B ∧ 0 < E ∧
      ∀ᶠ t : ℝ in atTop, Matched n α ε c C B t ∧
        ∀ p ∈ removed n α ε t, ∀ u ∈ added n α ε t,
          Link (zStar hα) E H t p.1 p.2 u.1 u.2 := by
  obtain ⟨c,C,hc,hC,hY⟩ := uniform_boundary n hα
  obtain ⟨δ,B,hδ,hB,h⟩ := strips_uniform hc hC
  let ε := min δ ((H-zStar hα^2)/(8*B))
  have hε : 0 < ε := lt_min hδ (div_pos (sub_pos.mpr hH) (by positivity))
  have hε' : ε*(8*B) ≤ H-zStar hα^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let E := (2*knownCritical n α 0 + B*ε)/zStar hα
  have h₀ : 0 < knownCritical n α 0 := FirstOrder.cutoff_positive (n+1) hα _
  have hz := (zStar_spec hα).1
  have hE : 0 < E := by unfold E; positivity
  have hE' : 2*knownCritical n α 0 + B*ε ≤ E*zStar hα := by
    unfold E;rw [div_mul_cancel₀ _ hz.ne']
  have hq : Tendsto (knownCritical n α) atTop (𝓝 (zStar hα^2)) :=
    FirstOrder.cutoff_limit (n+1) hα
  have hlim := (hq.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).eventually
    (gt_mem_nhds (show zStar hα^2 < H-4*B*ε by linarith))
  refine ⟨ε,c,C,B,E,hε,hc,hc.trans_le hC,hB,hE,?_⟩
  filter_upwards [hlim,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*E/zStar hα)]
    with t ht ht₂ ht'
  change knownCritical n α (t^2) < H-4*B*ε at ht
  have hp : 4 ≤ t^2 := by nlinarith
  have hm : Matched n α ε c C B t := by
    intro d hd m hm
    apply h _ (hY _ hp d hd)
    refine ⟨div_nonneg (mul_nonneg hε.le hm.1.le) (sq_nonneg _),?_⟩
    rw [div_le_iff₀ (by linarith : 0<t^2)]
    exact (mul_le_of_le_one_right hε.le hm.2).trans ((min_le_left _ _).trans
      (le_mul_of_one_le_right hδ.le (by linarith)))
  exact ⟨hm,fun _ h₁ _ h₂ => hm.link hα hc hB hε hE hE' (by linarith) ht' (by linarith) h₁ h₂⟩

end CLRT.Reserve
