module

public import CLRT.BoxGeometry
public import CLRT.BoxCenters
public import CLRT.BoxMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two transfers between the diverging centers

The geometric estimates place each transfer in a neighborhood on which the
analytic oscillation bound applies. Its support has enough central mass
for the comparison at the scale selected by the radial bound.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set

namespace CLRT.Scale

private theorem neighborhood_of_error {p x : Data} {δ : ℝ} (hq : 1 ≤ p.1.1)
    (hz : |x.1.2 - (p.1.2 / Real.sqrt p.1.1)*Real.sqrt p.1.1| ≤ δ)
    (ht : |x.1.1 - p.1.1| ≤ δ)
    (hx : |(x.2+x.1.2^2/x.1.1) - (p.2+(p.1.2 / Real.sqrt p.1.1)^2)| ≤ δ) :
    Neighborhood p x δ := by
  have hp := zero_lt_one.trans_le hq
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'] at hz
  rw [div_pow, Real.sq_sqrt hp.le] at hx
  exact ⟨hz,ht,hx⟩

private theorem geometry_swaps (n : ℕ) {α ξ τ η : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hη : η ∈ Ioo (0:ℝ) 1)
    (hgap : 1+32*η < 1/(2*τ)) (b C : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ p q : Data,
      BoxCenter n α A η b C p → BoxCenter n α A η b C q → p.1.1 = q.1.1 →
      let δ := Real.exp (-(3*η/2)*A^2)
      ∃ S : Swap (centralData (n+2)) coordQ (agreement ξ) (knownRule n hα),
        Real.exp ((-1/(2*τ)+2*η)*A^2) ≤ (∫ x, S.add.reject x ∂centralData (n+2)) ∧
        (∀ x, S.add.reject x ≠ 0 → 0 < x.1.1 ∧ 0 ≤ x.2 ∧ Neighborhood p x δ) ∧
        (∀ x, S.remove.reject x ≠ 0 → 0 < x.1.1 ∧ 0 ≤ x.2 ∧ Neighborhood q x δ) := by
  obtain ⟨U,_,hU⟩ := cell_geometry n hα hξ hη C
  filter_upwards [hU,box_swap n hα ξ U hτ hη.1 hη.2 hgap] with A hG hS
  intro p q hp hq he δ
  have h₁ := (hG _ _ _ hp.q hp.d hp.a hp.rim).1
  have h₂ := (hG _ _ _ hq.q hq.d hq.a hq.rim).2
  obtain ⟨hpq,hpd,hpur,hpdr,hpa,hpall⟩ := h₁
  obtain ⟨hqq,hqd,_,hqdr,hqa,hqall⟩ := h₂
  let r := Real.exp (-(4*η)*A^2)
  let e := Real.exp (-(2*η)*A^2)
  let a (y : Data) := y.1.2 / Real.sqrt y.1.1
  obtain ⟨S,hM,hs,ht⟩ := hS p.1.1 (a p) (p.2-e) (a q) (q.2+e) hpq hpur
    hp.a.1 hpa hpd hpdr hq.a.1 hqa hqd hqdr
    (fun x hx => ⟨(hpall x hx).1,(hpall x hx).2.1⟩) (by
      intro x hx
      have hx' : x ∈ cell q.1.1 (a q) (q.2+e) r := by rw [← he]; exact hx
      exact ⟨(hqall x hx').1,(hqall x hx').2.1⟩)
  refine ⟨S,hM,?_,?_⟩
  · intro x hx
    have hv := hs x hx
    obtain ⟨_,_,hz,hu,_,hg⟩ := hpall x hv
    exact ⟨(zero_lt_one.trans_le hpq).trans hv.1.1,
      ((zero_le_one.trans hpd).trans hv.2.2.1.le),neighborhood_of_error hpq hz hu hg⟩
  · intro x hx
    have hv : x ∈ cell q.1.1 (a q) (q.2+e) r := by rw [← he]; exact ht x hx
    obtain ⟨_,_,hz,hu,_,hg⟩ := hqall x hv
    exact ⟨(zero_lt_one.trans_le hqq).trans hv.1.1,
      ((zero_le_one.trans hqd).trans hv.2.2.1.le),neighborhood_of_error hqq hz hu hg⟩

private theorem center_swaps (n : ℕ) {α ξ τ η : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hη : η ∈ Ioo (0:ℝ) 1)
    (hgap : 1+32*η < 1/(2*τ)) :
    ∃ s > 0, ∀ᶠ A : ℝ in atTop, ∀ μ : FinitePrior Alt,
      Z τ μ * Real.exp (A^2/(2*τ)) / A^((n+2)+4) ≤ N (0 : Fin (n+2)) A μ →
      ∀ w ∈ Icc (-s) 0, Boxes n hα ξ τ η A μ w := by
  obtain ⟨b,hb,hO⟩ := box_oscillation n hη.1 hτ
  obtain ⟨C,s,hs,hC⟩ := box_centers n hα hη.1 hb
  refine ⟨s,hs,?_⟩
  filter_upwards [hO,hC,geometry_swaps n hα hξ hτ hη hgap b C,
    eventually_gt_atTop (0:ℝ)] with A hosc hc hg hA
  intro μ hN w hw
  have transfer {p q : Data} (hp : BoxCenter n α A η b C p)
      (hq : BoxCenter n α A η b C q) (he : p.1.1 = q.1.1) :
      CenterSwap n hα ξ τ η A μ p q := by
    obtain ⟨S,hM,hS,hT⟩ := hg p q hp hq he
    have hl : 0 < A^2/2 := by positivity
    refine ⟨S,hM,?_,?_⟩
    · intro x hx
      obtain ⟨hu,hd,hn⟩ := hS x hx
      have h := hosc μ hN p x (hl.trans_le hp.q.1) (hl.le.trans hp.d.1) hu hd hp.inside hn
      linarith only [(abs_sub_le_iff.mp h).2]
    · intro x hx
      obtain ⟨hu,hd,hn⟩ := hT x hx
      have h := hosc μ hN q x (hl.trans_le hq.q.1) (hl.le.trans hq.d.1) hu hd hq.inside hn
      linarith only [(abs_sub_le_iff.mp h).1]
  obtain ⟨hp,hq⟩ := hc w hw
  exact ⟨transfer hp hq rfl, transfer hq hp rfl⟩

/-- Appendix C, `eq:swap` and `eq:tiny`. For every admissible tilt below
one half, transfers in both directions between the two CLRT boundary
points have sufficient null mass and exponentially small normalized
error, uniformly over a nondegenerate real interval. -/
theorem box_estimates (n : ℕ) {α ξ τ : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hu : τ < 1/2) : BoxEstimates n hα ξ τ := by
  have hg : 1 < 1/(2*τ) := (one_lt_div (by positivity)).mpr (by linarith only [hu])
  have hb : 0 < min 1 ((1/(2*τ)-1)/32) := lt_min zero_lt_one (by linarith only [hg])
  obtain ⟨η,hη,hη'⟩ := exists_between hb
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hη'
  have hgap : 1+32*η < 1/(2*τ) := by linarith only [hr]
  obtain ⟨s,hs,h⟩ := center_swaps n hα hξ hτ ⟨hη,hl⟩ hgap
  intro μ A hv
  refine ⟨η,s,hη,hs,?_⟩
  filter_upwards [hv.growth.eventually h] with j hj
  exact hj (μ j) (hv.scale j)

end CLRT.Scale
