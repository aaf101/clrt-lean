module

public import CLRT.ComparisonReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Metric Set
namespace CLRT.Scale

/-- `eq:calibration-large`. Center the first semiaxis at the limiting
normal cutoff x. The second squared semiaxis is A²(1−w). -/
def windowEquation (n : ℕ) (α x A : ℝ) (w z : ℂ) :=
  ellipsoid n (x + z,(A:ℂ)*Complex.sqrt (1-w)) - (1-α)

theorem window_analytic (n : ℕ) (α x A : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => windowEquation n α x A p.1 p.2) (w,z) := by
  have hu : 1-w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by
      simpa using sub_pos.mpr ((Complex.re_le_norm w).trans_lt hw)))
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hu
  have hr : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sqrt (1-p.1)) (w,z) :=
    hs.comp_of_eq (analyticAt_const.fun_sub analyticAt_fst) rfl
  exact ((ellipsoid_analytic n _).comp
    ((analyticAt_const.fun_add analyticAt_snd).prod (analyticAt_const.fun_mul hr))).fun_sub
      analyticAt_const


/-- The analytic perturbation at the limiting radial CDF has nonzero
slope and a radius independent of the observation scale. -/
theorem window_linear {α x : ℝ} (hx : 0 < x)
    (hq : (chiSqLaw 1).real (Iic (x^2)) = 1-α) :
    ∃ r δ : ℝ, 0 < r ∧ r < x ∧ 0 < δ ∧ ∃ a : ℂ, a ≠ 0 ∧
      ∀ H : ℂ → ℂ,
      (∀ z ∈ closedBall (0:ℂ) (2*r), ‖H z - (radialCDF 0 (x+z) - (1-α))‖ ≤ δ) →
      ∀ z ∈ closedBall (0:ℂ) (2*r), ‖H z / a - z‖ ≤ r/4 := by
  let D (_ : Unit) (z : ℂ) := radialCDF 0 (x+z) - (1-α)
  have hd (t : Unit) (z : ℂ) :
      HasDerivAt (D t) (deriv (radialCDF 0) (x+z)) z := by
    simpa only [mul_one] using!
      (((radialCDF_analytic 0 _).differentiableAt.hasDerivAt.comp z
        ((hasDerivAt_id' z).const_add (x:ℂ))).sub_const (1-(α:ℂ)))
  have h0 : ∀ t, D t 0 = 0 := by
    intro t
    simp only [D,add_zero,radialCDF_real 0 hx,zero_add,hq,Complex.ofReal_sub,
      Complex.ofReal_one,sub_self]
  have ha : ∀ t, deriv (D t) 0 ≠ 0 := by
    intro t
    rw [(hd t 0).deriv,add_zero]
    intro h
    have h' := radialCDF_deriv_pos 0 hx
    rw [h,Complex.zero_re] at h'
    exact lt_irrefl _ h'
  have hc : Continuous (fun p : Unit × ℂ => deriv (D p.1) p.2) := by
    simp only [(hd _ _).deriv]
    exact continuous_iff_continuousAt.mpr fun p =>
      (radialCDF_analytic 0 _).deriv.continuousAt.comp
        (continuousAt_const.add continuousAt_snd)
  obtain ⟨r,δ,hr,hrx,hδ,h⟩ := MovingRoot.uniform_approx h0 ha hc
    (fun t z => (hd t z).differentiableAt) hx
  exact ⟨r,δ,hr,hrx,hδ,_,ha (),h ()⟩


open scoped ComplexOrder in
/-- On the real interval the positive semiaxis is already known. By the
marginal limit its displacement lies in the uniqueness disk. -/
theorem window_real (n : ℕ) {α x r : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hx : 0 < x)
    (hq : (chiSqLaw 1).real (Iic (x^2)) = 1-α) (hr : 0 < r) :
    ∀ᶠ A : ℝ in atTop, ∀ w : ℝ, |w| ≤ 1/2 →
      let z := Real.sqrt (axisCut n α (A^2*(1-w)))
      0 < z ∧ ‖(z:ℂ)-x‖ ≤ r ∧ windowEquation n α x A w (z-x) = 0 := by
  have ht := (axisCut_limit n hα (sq_pos_of_pos hx) hq).sqrt
  rw [Real.sqrt_sq hx.le] at ht
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((axisCut_eventually n hα).and
    (ht.eventually (Metric.ball_mem_nhds x hr)))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).eventually
      (eventually_ge_atTop (2*L))] with A hA hAL
  intro w hw
  have hle := le_trans (le_abs_self _) hw
  have hw' : 0 < 1-w := by linarith
  let X := A^2*(1-w)
  have hX : L ≤ X := by
    unfold X
    linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg A)]
  have hc := (hL _ hX).1.1
  have hm := (hL _ hX).1.2.1
  have hdist := mem_ball.mp (hL _ hX).2
  rw [dist_eq_norm] at hdist
  let z := Real.sqrt (axisCut n α X)
  refine ⟨Real.sqrt_pos_of_pos hc,?_,?_⟩
  · rw [← Complex.ofReal_sub,Complex.norm_real]
    exact hdist.le
  · change windowEquation n α x A w ((z:ℂ)-x) = 0
    have hh : Complex.sqrt (1-w) = ↑(Real.sqrt (1-w)) := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.sqrt_of_nonneg (by exact_mod_cast hw'.le),Complex.ofReal_re]
    rw [windowEquation,add_sub_cancel,hh,← Complex.ofReal_mul,
      ellipsoid_real n z _ (Real.sqrt_pos_of_pos hc) (mul_pos hA (Real.sqrt_pos_of_pos hw')),
      mul_pow,Real.sq_sqrt hw'.le,show z^2 = axisCut n α X from Real.sq_sqrt hc.le,
      show A^2*(1-w) = X from rfl,hm,Complex.ofReal_sub,Complex.ofReal_one,sub_self]

end CLRT.Scale
