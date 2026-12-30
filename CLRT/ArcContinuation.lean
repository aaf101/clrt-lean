module

public import CLRT.ArcLift
public import CLRT.PositiveBranch
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter Metric Topology
namespace CLRT

private theorem positiveArcPoint (n : ℕ) {α x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : ellipsoid n (x,y) = 1 - α) : ((x:ℂ),(y:ℂ)) ∈ PositiveBranch n α := by
  rw [ellipsoid_real n x y hx hy, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_inj] at he
  exact ⟨x^2,y^2,sq_pos_of_pos hx,sq_pos_of_pos hy,he,
    by rw [Real.sqrt_sq hx.le,Real.sqrt_sq hy.le]⟩

/-- `lem:exact`. Join the lifted arc to the positive real calibration
branch. All points of the union lie on the same regular level. -/
theorem TrialArc.continue (n : ℕ) {α r R : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (A : TrialArc n α r R) :
    ∃ w : ℂ, ‖w‖ ≤ ‖A.b 1‖ * Real.exp (r/4) ∧
      ∃ S : Set (ℂ × ℂ), IsPreconnected S ∧ LocalGraphs S ∧
      MapsTo (rootPair n α) (Ioi 0) S ∧ (R * Complex.I,w) ∈ S := by
  obtain ⟨w,hw,S,hs,⟨x,y,hx,hy,hxy⟩,hend,he⟩ := A.lift hr
  have hm := positiveArcPoint n hx hy (he _ hxy).1
  have hfull : ∀ p ∈ PositiveBranch n α ∪ S, ellipsoid n p = 1 - α ∧
      deriv (fun v => ellipsoid n (p.1,v)) p.2 ≠ 0 := by
    rintro p (hp|hp)
    · simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
        positiveBranch_regular n α (ellipsoid_real n) (fun p _ => ellipsoid_analytic n p) p hp
    · exact he p hp
  exact ⟨w,hw,PositiveBranch n α ∪ S,
    (positiveBranch_preconnected n hα).union _ hm hxy hs,
    localGraphs_of_regular (fun p _ => ellipsoid_analytic n p)
      (fun p h => (hfull p h).1) (fun p h => (hfull p h).2),
    fun _ h => Or.inl (rootPair_positiveBranch n hα h),Or.inr hend⟩


/-- `lem:exact`. Approximate calibration on disks along trial arcs is
sufficient. The lifted endpoints inherit both required decay properties. -/
theorem calibrationPath_of_trials (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hc : TrialArcs n α) : CalibrationPath n α := by
  obtain ⟨r,hr,R,A,hR,hb,hRb⟩ := hc
  choose w hw hs using fun j => TrialArc.continue n hα hr (A j)
  refine ⟨R,w,hR,?_,?_,hs⟩
  · have ht := hb.mul_const (Real.exp (r/4))
    rw [zero_mul] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) hw ht
  · have ht := hRb.mul_const (Real.exp (r/4))
    rw [zero_mul] at ht
    apply squeeze_zero' _ _ ht
    · filter_upwards [hR.eventually (eventually_ge_atTop 0)] with j hj
      exact mul_nonneg hj (norm_nonneg _)
    · filter_upwards [hR.eventually (eventually_ge_atTop 0)] with j hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw j) hj

end CLRT
