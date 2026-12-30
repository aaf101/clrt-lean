module

public import CLRT.BoxGeometryOffset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Acceptance and rejection cells at a diverging scale

The standardized cells stay a distance of order exp(-2ηA²) from
the CLRT boundary. Their side length exp(-4ηA²) makes the variation
of the offset and the deviation from the center uniformly small.
-/

@[expose] public section
noncomputable section

open Set Filter Real
namespace CLRT.Scale

private theorem scales {η : ℝ} (hη : 0 < η) (K : ℝ) :
    ∀ᶠ B : ℝ in atTop,
      let r := Real.exp (-(4*η)*B)
      let e := Real.exp (-(2*η)*B)
      let δ := Real.exp (-(3*η/2)*B)
      r ≤ 1 ∧ e ≤ 1 ∧ 2*K*B*r ≤ e ∧ 2*e ≤ δ := by
  have he := tendsto_exp_mul_div_rpow_atTop 1 (2*η) (by positivity)
  have hδ : Tendsto (fun B : ℝ => Real.exp ((η/2)*B)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (eventually_ge_atTop (2*K)),
    hδ.eventually (eventually_ge_atTop 2)] with B hB h h'
  rw [Real.rpow_one,le_div_iff₀ hB] at h
  dsimp only
  refine ⟨Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)),
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)),?_,?_⟩
  · rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub,
      show -(2*η)*B - -(4*η)*B = 2*η*B by ring]
    exact h
  · rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub,
      show -(3*η/2)*B - -(2*η)*B = (η/2)*B by ring]
    exact h'

variable {a q d d' C r ξ η B e δ : ℝ} {x : Data}

private theorem free_cell (hξ : 0 ≤ ξ) (hq : 1 + ξ ≤ q)
    (ha : 0 ≤ a) (hC : a+r ≤ C) (hd' : ξ+ξ*C^2 ≤ d') (hx : x ∈ cell q a d' r) :
    x ∉ agreement ξ := by
  obtain ⟨hQ,hy,hD⟩ := hx
  have hp : 0 < x.1.1 := by linarith only [hQ.1,hξ,hq]
  have h : 1 ≤ x.1.1 - ξ := by linarith only [hQ.1,hq]
  have hu : (x.1.2 / √x.1.1)^2 ≤ C^2 :=
    pow_le_pow_left₀ (ha.trans hy.1.le) (hy.2.trans hC) _
  rw [div_pow,Real.sq_sqrt hp.le] at hu
  have he : endpoint ξ x.1.1 x.1.2 ≤ ξ + ξ*C^2 := by
    rw [endpoint,div_mul_eq_div_div, mul_div_assoc]
    apply add_le_add le_rfl
    exact (div_le_self (by positivity) h).trans (mul_le_mul_of_nonneg_left hu hξ)
  exact not_le.mpr ((change_interval x.1.1 x.1.2 x.2 ξ hξ).mpr
    ⟨by linarith only [h], (he.trans hd').trans_lt hD.1⟩)

private theorem z_move (hB : 1 ≤ B) (hq : 1 ≤ q) (hu : q+r ≤ 2*B)
    (ha : 0 ≤ a) (hC : a+r ≤ C) (hx : x ∈ cell q a d' r) :
    |x.1.2 - a*√q| ≤ (2+C)*B*r := by
  obtain ⟨hQ,hy,_⟩ := hx
  have hr : 0 ≤ r := by linarith only [hQ.1,hQ.2]
  have hq' := zero_le_one.trans hq
  have hQ' := hq'.trans_lt hQ.1
  have hs : √x.1.1 ≤ 2*B := Real.sqrt_le_iff.mpr
    ⟨by linarith only [hB], (hQ.2.trans hu).trans (by nlinarith only [hB])⟩
  have ht := Real.sqrt_le_sqrt hQ.1.le
  have hp : √x.1.1 - √q ≤ r := by
    have hg : 1 ≤ √x.1.1 + √q :=
      (Real.le_sqrt_of_sq_le (by simpa using hq : (1:ℝ)^2 ≤ q)).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    calc
      _ ≤ (√x.1.1 + √q) * (√x.1.1 - √q) :=
        le_mul_of_one_le_left (sub_nonneg.mpr ht) hg
      _ ≤ r := by rw [← sq_sub_sq,Real.sq_sqrt hQ'.le, Real.sq_sqrt hq']; linarith only [hQ.2]
  have h₀ := sub_nonneg.mpr hy.1.le
  have h₁ := sub_le_iff_le_add'.mpr hy.2
  have haC : a ≤ C := by linarith only [hr,hC]
  have he : x.1.2 - a*√q = (x.1.2 / √x.1.1 - a)*√x.1.1 + a*(√x.1.1 - √q) := by
    rw [sub_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hQ').ne']
    ring
  rw [he, abs_of_nonneg (add_nonneg (mul_nonneg h₀ (Real.sqrt_nonneg _))
    (mul_nonneg ha (sub_nonneg.mpr ht)))]
  calc
    _ ≤ r*(2*B) + (C*B)*r := by
      have hCB := haC.trans (le_mul_of_one_le_right (ha.trans haC) hB)
      exact add_le_add (mul_le_mul h₁ hs (Real.sqrt_nonneg _) hr)
        (mul_le_mul hCB hp (sub_nonneg.mpr ht) (ha.trans hCB))
    _ = _ := by ring

private theorem center_error (hB : 1 ≤ B) (hq : 1 ≤ q) (hu : q+r ≤ 2*B)
    (ha : 0 ≤ a) (hC : a+r ≤ C) (hd : |d'-d| ≤ e)
    (h₀ : 0 ≤ r) (hr : (2+2*C)*B*r ≤ e) (hδ : 2*e ≤ δ)
    (hx : x ∈ cell q a d' r) :
    |x.1.2 - a*√q| ≤ δ ∧ |x.1.1 - q| ≤ δ ∧ |x.2 - d| ≤ δ ∧
    |(x.2 + x.1.2^2/x.1.1) - (d + a^2)| ≤ δ := by
  have hz := z_move hB hq hu ha hC hx
  obtain ⟨hQ,hy,hD⟩ := hx
  have hCp : 0 ≤ C := by linarith only [hC,h₀,ha]
  have hbr : 0 ≤ B*r := mul_nonneg (zero_le_one.trans hB) h₀
  have her : 0 ≤ e := (abs_nonneg _).trans hd
  have ht : r + 2*C*r ≤ e := by
    have hl := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (show 0 ≤ 2+2*C by positivity) hB) h₀
    linarith only [hr,hl,h₀]
  have hr' : r ≤ e := by linarith only [ht,mul_nonneg hCp h₀]
  have hd' : |x.2 - d| ≤ r + e := by
    rw [show x.2-d = (x.2-d')+(d'-d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (sub_pos.mpr hD.1)]
    exact add_le_add (sub_le_iff_le_add'.mpr hD.2) hd
  refine ⟨?_,?_,by linarith only [hd',hr',hδ],?_⟩
  · linarith only [hz,hr,hδ,her,mul_nonneg hCp hbr]
  · rw [abs_of_pos (sub_pos.mpr hQ.1)]
    linarith only [hQ.2,hr',her,hδ]
  · have hs := cell_sq_le ha hy hC
    rw [div_pow, Real.sq_sqrt ((zero_le_one.trans hq).trans hQ.1.le)] at hs
    rw [show x.2 + x.1.2^2/x.1.1 - (d + a^2) =
      (x.2-d) + (x.1.2^2/x.1.1-a^2) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hd',hs,ht,hδ])

variable {α m u : ℝ}

private theorem cell_decision (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1)
    (hm : 0 < m) (hm' : (chiCalibration n).F m = 1-α)
    (hB : 1 ≤ B) (hcB : knownCritical n α 0 ≤ B)
    (hq : 1 ≤ q) (hu : q+r ≤ 2*B)
    (ha : 0 ≤ a) (hC : a+r ≤ C) (hd : 0 ≤ d)
    (he : (q + knownCritical n α q)*(1-a^2/knownCritical n α q) = d)
    (hsep : (2 + 3*((2*C+1)/m))*B*r + r < e)
    (hs : (d' = d-e ∧ u = 0) ∨ (d' = d+e ∧ u = 1))
    (hx : x ∈ cell q a d' r) : (knownRule n hα).reject x = u := by
  have hh := abs_le.mp (cell_offset n hα hm hm' hB hcB hq hu ha hC hd he hx)
  obtain ⟨hd₁,hd₂⟩ := hx.2.2
  rw [offset_rule n hα x]
  rcases hs with ⟨hs,rfl⟩|⟨hs,rfl⟩
  · exact ite_eq_right (by linarith only [hh.2,hsep,hs,hd₂])
  · exact ite_eq_left (by linarith only [hh.1,hsep,hs,hd₁,hd₂])

private theorem radii (hB : 1 ≤ B) (hC : 0 ≤ C) (hm : 0 < m)
    (hr : 0 ≤ r) (he : 0 < e)
    (h : 2*(4+2*C+3*((2*C+1)/m))*B*r ≤ e) :
    (2+3*((2*C+1)/m))*B*r + r < e ∧ (2+2*C)*B*r ≤ e := by
  have h₁ := mul_le_mul_of_nonneg_right hB hr
  have h₂ := mul_nonneg hC (mul_nonneg (zero_le_one.trans hB) hr)
  have h₃ := mul_nonneg (show 0 ≤ (2*C+1)/m by positivity) (mul_nonneg (zero_le_one.trans hB) hr)
  constructor
  · linarith only [h,h₁,h₂,hr,he]
  · linarith only [h,h₁,h₃,hr,he]

private theorem one_cell (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hm : 0 < m) (hm' : (chiCalibration n).F m = 1-α)
    (hη : η ≤ 1) (hn : 2 ≤ (η/2)*B)
    (hB : 1 ≤ B) (hcB : knownCritical n α 0 ≤ B)
    (hξB : 2+ξ+ξ*C^2 ≤ B/2)
    (hr : r ∈ Ioc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) 1)
    (hsep : 2*(4+2*C+3*((2*C+1)/m))*B*r ≤ e) (hδ : 2*e ≤ δ)
    (hq : q ∈ Icc (B/2) ((1+η/2)*B))
    (hd : d ∈ Icc (B/2) ((1+η/2)*B))
    (ha : 0 ≤ a) (hC : a+r ≤ C)
    (hb : (q + knownCritical n α q)*(1-a^2/knownCritical n α q) = d)
    (hs : (d' = d-e ∧ u = 0) ∨ (d' = d+e ∧ u = 1)) :
    1 ≤ q ∧ 1 ≤ d' ∧ q+r ≤ (1+η)*B ∧ d'+r ≤ (1+η)*B ∧ a+r ≤ C ∧
    ∀ x ∈ cell q a d' r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = u ∧
      |x.1.2 - a*√q| ≤ δ ∧ |x.1.1 - q| ≤ δ ∧ |x.2 - d| ≤ δ ∧
      |(x.2+x.1.2^2/x.1.1) - (d + a^2)| ≤ δ := by
  have hξ' := mul_nonneg hξ (sq_nonneg C)
  have hq' : 1+ξ ≤ q := by linarith only [hξB,hq.1,hξ']
  have hq₁ : 1 ≤ q := by linarith only [hξ,hq']
  have hq₂ : q+r ≤ (1+η)*B := by linarith only [hq.2,hr.2,hn]
  have hu : q+r ≤ 2*B := by
    linarith only [hq₂,mul_le_mul_of_nonneg_right hη (zero_le_one.trans hB)]
  have hd₀ : 0 ≤ d := by linarith only [hd.1,hB]
  have hdd : |d'-d| ≤ e := by
    rcases hs with ⟨hs,_⟩|⟨hs,_⟩
    · rw [hs,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos he.1]
    · rw [hs,add_sub_cancel_left,abs_of_pos he.1]
  have hl : ξ+ξ*C^2 ≤ d' := by linarith only [hξB,hd.1,(abs_le.mp hdd).1,he.2]
  have hd₁ : 1 ≤ d' := by linarith only [hξB,hd.1,(abs_le.mp hdd).1,he.2,hξ,hξ']
  have hd₂ : d'+r ≤ (1+η)*B := by linarith only [hd.2,hn,he.2,hr.2,(abs_le.mp hdd).2]
  obtain ⟨h₁,h₂⟩ := radii hB ((add_nonneg ha hr.1.le).trans hC) hm hr.1.le he.1 hsep
  refine ⟨hq₁,hd₁,hq₂,hd₂,hC,?_⟩
  intro x hx
  exact ⟨free_cell hξ hq' ha hC hl hx,
    cell_decision n hα hm hm' hB hcB hq₁ hu ha hC hd₀ hb h₁ hs hx,
    center_error hB hq₁ hu ha hC hdd hr.1.le h₂ hδ hx⟩

/-- Appendix `sec:boundary`, for the box comparison leading to `eq:compare`.
At every sufficiently large A, the two cells lie on opposite sides of the
CLRT boundary outside the agreement region. Both remain exponentially
close to the same center in the original (x,z,q) coordinates. -/
theorem cell_geometry (n : ℕ) (hα : α ∈ Ioo (0:ℝ) 1) (hξ : 0 ≤ ξ)
    (hη : η ∈ Ioo (0:ℝ) 1) (C₀ : ℝ) :
    ∃ C > 0, ∀ᶠ A : ℝ in atTop, ∀ q a d : ℝ,
      q ∈ Icc (A^2/2) ((1+η/2)*A^2) → d ∈ Icc (A^2/2) ((1+η/2)*A^2) →
      a ∈ Icc 0 C₀ → (q+knownCritical n α q)*(1-a^2/knownCritical n α q) = d →
      let r := Real.exp (-(4*η)*A^2)
      let e := Real.exp (-(2*η)*A^2)
      let δ := Real.exp (-(3*η/2)*A^2)
      let H := fun d' u : ℝ =>
        1 ≤ q ∧ 1 ≤ d' ∧ q+r ≤ (1+η)*A^2 ∧ d'+r ≤ (1+η)*A^2 ∧ a+r ≤ C ∧
        ∀ x ∈ cell q a d' r, x ∉ agreement ξ ∧ (knownRule n hα).reject x = u ∧
          |x.1.2 - a*√q| ≤ δ ∧ |x.1.1 - q| ≤ δ ∧ |x.2 - d| ≤ δ ∧
          |(x.2+x.1.2^2/x.1.1) - (d + a^2)| ≤ δ
      H (d-e) 0 ∧ H (d+e) 1 := by
  let C := |C₀|+1
  obtain ⟨m,⟨hm,hm'⟩,_⟩ := Calibration.exists_unique_marginal (chiCalibration n) hα
  refine ⟨C,by unfold C; positivity,?_⟩
  have hB : Tendsto (fun A : ℝ => A^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hB.eventually (scales hη.1 (4+2*C+3*((2*C+1)/m))),
    hB.eventually (eventually_ge_atTop 1),
    hB.eventually (eventually_ge_atTop (knownCritical n α 0)),
    hB.eventually (eventually_ge_atTop (2*(2+ξ+ξ*C^2))),
    (hB.const_mul_atTop (half_pos hη.1)).eventually (eventually_ge_atTop 2)]
    with A hc hA h₀ h₁ h₂
  intro q a d hq hd ha he r e δ H
  obtain ⟨hr,he',hsep,hδ⟩ := hc
  have hC : a+r ≤ C := add_le_add (ha.2.trans (le_abs_self _)) hr
  have hξB : 2+ξ+ξ*C^2 ≤ A^2/2 := by linarith only [h₁]
  have h {d' u : ℝ} (hs : (d' = d-e ∧ u = 0) ∨ (d' = d+e ∧ u = 1)) : H d' u :=
    one_cell n hα hξ hm hm' hη.2.le h₂ hA h₀ hξB ⟨Real.exp_pos _,hr⟩
      ⟨Real.exp_pos _,he'⟩ hsep hδ hq hd ha.1 hC he hs
  exact ⟨h (.inl ⟨rfl,rfl⟩),h (.inr ⟨rfl,rfl⟩)⟩

end CLRT.Scale
