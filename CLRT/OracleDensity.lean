module

public import CLRT.FirstDensityBounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace CLRT.Oracle
open FirstOrder Inversion

private theorem central_envelope {p : ℝ → ℝ} {B γ R : ℝ}
    (hp : LocalDensity p B) (hγ : 0 < γ) (hR : 0 < R) :
    R * (∫ s, Real.exp (-γ*(R*s)^2) * p s) ≤ (∫ h : ℝ, Real.exp (-γ*h^2)) * B := by
  have he := Measure.integral_comp_div (fun s => Real.exp (-γ*(R*s)^2) * p s) R
  simp only [abs_of_pos hR, smul_eq_mul, mul_div_cancel₀ _ hR.ne'] at he
  rw [← he, ← integral_mul_const]
  have hi := integrable_exp_neg_mul_sq hγ
  have hm : Measurable (fun h => p (h/R)) := hp.measurable.comp (measurable_id.div_const R)
  have hu (h : ℝ) : ‖p (h/R)‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp.bounded _).1]
    exact (hp.bounded _).2
  exact integral_mono (hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hu)) (hi.mul_const B)
    (fun h => mul_le_mul_of_nonneg_left (hp.bounded (h/R)).2 (Real.exp_pos _).le)

/-- `cor:rate`, `sec:dirproof`. Averaging a Gaussian envelope in the
first shift over the original coefficient density gains a factor `1/R`.
Only continuity at the null is needed. -/
theorem density_envelope (C : Coordinates) {w : ℝ → ℝ} (hw : Measurable w)
    (hn : ∀ β, 0 ≤ w β) (hi : (∫ β, w β) = 1) (hc : ContinuousAt w C.β₀)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ R : ℝ in atTop,
      R * (∫ β, Real.exp (-γ * (R*(coefficient C β).1)^2) * w β) ≤ L := by
  obtain ⟨ε,B,p,hd⟩ := coefficient_density C hw hn hc
  let M := (∫ h : ℝ, Real.exp (-γ*h^2)) * B
  refine ⟨|M|+1,by positivity,?_⟩
  have ht := tail_vanishes zero_le_one (mul_pos hγ (sq_pos_of_pos hd.pos))
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds zero_lt_one)] with R hR hr
  let F := fun x : ℝ × ℝ => Real.exp (-γ*(R*x.1)^2)
  have hm : Measurable F := by unfold F; fun_prop
  have hb (x) : F x ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _))⟩
  have hu := hd.upper hn hi hm hb (R := R) zero_le_one hγ (fun _ => (one_mul _).ge)
  refine (mul_le_mul_of_nonneg_left hu hR.le).trans ?_
  rw [mul_add]
  exact add_le_add ((central_envelope hd.density hγ hR).trans (le_abs_self M)) hr.le

end CLRT.Oracle
