module
public import CLRT.AnnulusCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

import Mathlib.Tactic.FieldSimp

/-! Pointwise loss from moving off the boundary (`sec:rapid`). -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
namespace CLRT.Annulus

open Conditional (gaussian)
variable {k n : ℕ} {α : ℝ}
open FirstOrder Reserve Rates ABC
variable {hα : α ∈ Ioo (0:ℝ) 1} {C : Coordinates} {B t d w c : ℝ}
  {K : Columns (n+2) → ℝ} {ψ : Test (Columns (n+2))}

theorem small_log : ∀ᶠ B : ℝ in atTop, (log B)^2 ≤ B^2/64 := by
  filter_upwards [isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num),
    eventually_ge_atTop (1:ℝ)] with B h hB
  change ‖log B‖ ≤ 1/8 * ‖B‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hB),
    abs_of_nonneg (by linarith : 0 ≤ B)] at h
  nlinarith [sq_le_sq₀ (log_nonneg hB) (show 0 ≤ 1/8*B by linarith) |>.mpr h]

theorem core_bounds {p : Columns (n+2)} {U : ℝ} (hB : 0 < B)
    (hl : (log B)^2 ≤ B^2/64) (hp : p ∈ core (n+2) B U) :
    0 < strength p.2 ∧ dStat p ≤ (log B)^2 ∧ dStat p ≤ (strength p.2)^2 / 16 := by
  have ht := hp.1.1
  have hd : dStat p ≤ (log B)^2 :=
    (sub_le_self _ (yStat_nonneg p)).trans hp.2
  exact ⟨by linarith,hd,hd.trans (hl.trans (by
    nlinarith [sq_le_sq₀ (show 0 ≤ B/2 by linarith) (sqrt_nonneg (colSq p.2)) |>.mpr ht]))⟩

private theorem delta_sign (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (p : Columns (n+2)) (ht : 0 < strength p.2) :
    if yStat p ≤ Y n α (strength p.2) (dStat p) then 0 ≤ delta ψ (clrtLevel n hα).1 p
    else delta ψ (clrtLevel n hα).1 p ≤ 0 := by
  have hq : 0 < colSq p.2 := (sq_pos_of_pos ht).trans_eq (strength_sq _)
  have hc : 0 < knownCritical n α (colSq p.2) := cutoff_positive (n+1) hα _
  have he : lrStatistic (colSq p.1) (colSq p.2) (colDot p.1 p.2) ≤ knownCritical n α (colSq p.2) ↔
      yStat p ≤ Y n α (strength p.2) (dStat p) := by
    rw [lr_le_iff _ _ _ _ hc, acceptance_iff _ _ _ _ (yStat p) (dStat p) hq hc rfl rfl,
      Reserve.Y,strength_sq,Rates.boundary,← le_sub_iff_add_le,div_le_iff₀ hc,mul_comm]
  have hr : (clrtLevel n hα).1.reject p = _ :=
    clrt_reject (knownCritical_measurable n hα) p.1 p.2
  unfold delta
  rw [hr]
  split
  · next h => rw [ite_eq_right (not_lt.mpr (he.mpr h)),sub_zero]; exact (ψ.bounds _).1
  · next h => rw [ite_eq_left (lt_of_not_ge (mt he.mp h))]; exact sub_nonpos.mpr (ψ.bounds _).2

def far (n : ℕ) (α B w : ℝ) : Set (Columns (n+2)) :=
  (band (n+2) B ∩ {p | colSq p.1 ≤ (log B)^2}) \ thin n α B w

def Slope (K : Columns (n+2) → ℝ) (c B : ℝ) :=
  ∀ t ∈ Icc (5*B/4) (7*B/4), ∀ y r d : ℝ, 0 ≤ y → y ≤ r → 0 ≤ d →
    c*(r-y) ≤ reduced K t r d - reduced K t y d

def Increasing (K : Columns (n+2) → ℝ) :=
  ∀ t : ℝ, ∀ {d : ℝ}, 0 ≤ d → MonotoneOn (fun y => reduced K t y d) (Ici 0)

private theorem at_data (hm : SymmetricKernel K) (p : Columns (n+2))
    (ht : 0 < strength p.2) :
    average K p = reduced K (strength p.2) (yStat p) (dStat p) := by
  apply reduce hm _ _ (yStat_nonneg p) (dStat_nonneg p) (by unfold dStat; ring)
    (strength_sq _).symm
  have he : colDot p.2 p.1 = colDot p.1 p.2 := by simp [colDot,mul_comm]
  rw [he,yStat,strength_sq,mul_div_cancel₀ _ ((sq_pos_of_pos ht).trans_eq (strength_sq _)).ne']

private theorem ordered_cost {m h y r : ℝ} {f : ℝ → ℝ}
    (hs : if y ≤ r then 0 ≤ h else h ≤ 0)
    (hl : y ≤ r → m ≤ f r - f y) (hr : r ≤ y → m ≤ f y - f r) :
    h * (f y - f r) + m * |h| ≤ 0 := by
  split at hs
  · next hy => rw [abs_of_nonneg hs]; nlinarith [mul_le_mul_of_nonneg_right (hl hy) hs]
  · next hy => rw [abs_of_nonpos hs]; nlinarith [mul_le_mul_of_nonpos_right (hr (le_of_not_ge hy)) hs]

def penalty (n : ℕ) (α B w c : ℝ) : Columns (n+2) → ℝ :=
  (far n α B w).indicator (fun _ => c*w)

private theorem lower_slope (hi : Increasing K) (hs : Slope K c B)
    (hc : 0 ≤ c) {p : Columns (n+2)} {y r : ℝ}
    (he : |Upper.offset n α p| = r-y) (hy : 0 ≤ y) (hr : y ≤ r) :
    penalty n α B w c p ≤
      reduced K (strength p.2) r (dStat p) - reduced K (strength p.2) y (dStat p) := by
  by_cases hf : p ∈ far n α B w
  · have hw : w ≤ |Upper.offset n α p| := le_of_not_gt fun hl => hf.2 ⟨hf.1.1,hl⟩
    rw [penalty,indicator_of_mem hf]
    exact (mul_le_mul_of_nonneg_left (hw.trans_eq he) hc).trans
      (hs _ hf.1.1 _ _ _ hy hr (dStat_nonneg p))
  · rw [penalty,indicator_of_notMem hf]
    exact sub_nonneg.mpr (hi _ (dStat_nonneg p) hy (hy.trans hr) hr)

theorem rearrange (hα : α ∈ Ioo (0:ℝ) 1) (ψ : Test (Columns (n+2)))
    (hm : SymmetricKernel K) (hi : Increasing K) (hs : Slope K c B) (hc : 0 ≤ c)
    {p : Columns (n+2)} (ht : 0 < strength p.2) (hd : dStat p ≤ (strength p.2)^2 / 16)
    (R w : ℝ) :
    delta ψ (clrtLevel n hα).1 p * adjusted K α p +
      penalty n α B w c p * |delta ψ (clrtLevel n hα).1 p| ≤
    |boundaryValue K α (strength p.2) (dStat p) - R| + delta ψ (clrtLevel n hα).1 p * R := by
  let t := strength p.2
  let d := dStat p
  let r := Reserve.Y n α t d
  let f := fun y => reduced K t y d
  have hr : 0 ≤ r := by
    have hq : 0 < knownCritical n α (t^2) := cutoff_positive (n+1) hα _
    refine mul_nonneg hq.le (sub_nonneg.mpr ((div_le_one (by positivity : 0 < t^2 + knownCritical n α (t^2))).mpr ?_))
    change d ≤ t^2/16 at hd
    linarith [sq_nonneg t]
  have he : Upper.offset n α p = r - yStat p := by
    unfold r Reserve.Y t; rw [strength_sq]; rfl
  have hh := ordered_cost (m := penalty n α B w c p) (f := f) (delta_sign hα ψ p ht)
    (fun hy => lower_slope hi hs hc (by rw [he,abs_of_nonneg (sub_nonneg.mpr hy)])
      (yStat_nonneg p) hy)
    (fun hy => lower_slope hi hs hc (by rw [he,abs_of_nonpos (sub_nonpos.mpr hy),neg_sub])
      hr hy)
  have hcost : delta ψ (clrtLevel n hα).1 p * (boundaryValue K α t d - R) ≤
      |boundaryValue K α t d - R| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (delta_le _ _ _))
  have had : adjusted K α p = f (yStat p) - f r + boundaryValue K α t d := by
    unfold adjusted center
    rw [at_data hm p ht,← strength_sq p.2]
    unfold f boundaryValue r t d; ring
  rw [had]
  change _ ≤ |boundaryValue K α t d - R| + _
  change _ * (f (yStat p) - f r) + _ ≤ _ at hh
  linarith only [hh,hcost]

end CLRT.Annulus
