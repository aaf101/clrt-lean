module

public import CLRT.SingularityPositiveDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.MetricSpace.Contracting

/-! Lagrange inversion for the small analytic map in `lem:cal`. We use a
logarithmic contour integral. Its analytic term is the logarithm of one
minus a divided difference, bounded away from the branch cut. -/

@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped Real
namespace CLRT.Laplace

variable {Ψ : ℂ → ℂ} {ρ : ℝ} {w : ℂ}

private def term (Ψ : ℂ → ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  (Ψ z / z) ^ (i+1) / ((i:ℂ)+1)

private theorem term_integral (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ)) (i : ℕ) :
    (∮ z in C(0,ρ), term Ψ i z) = (2*π*Complex.I) *
      (Singularity.coeff (fun z => Ψ z ^ (i+1)) 0 i / ((i:ℂ)+1)) := by
  have hd : DifferentiableOn ℂ (fun z => Ψ z ^ (i+1)) (closedBall (0:ℂ) ρ) :=
    ha.differentiableOn.pow _
  have he : term Ψ i = fun z : ℂ => ((i:ℂ)+1)⁻¹ *
      ((1 / (z-0)^(i+1)) • (Ψ z ^ (i+1))) := by
    funext z
    rw [term, smul_eq_mul, div_pow, sub_zero]
    simp only [div_eq_mul_inv]
    ring
  rw [he, circleIntegral.integral_const_mul,
    DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr i hd,
    smul_eq_mul, Singularity.coeff]
  simp only [div_eq_mul_inv]
  ring

private theorem term_continuous (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ)) (i : ℕ) :
    ContinuousOn (term Ψ i) (sphere (0:ℂ) ρ) := by
  exact (((ha.continuousOn.mono sphere_subset_closedBall).div continuousOn_id
    (fun _ hz => ne_of_mem_sphere hz hr.ne')).pow _).div_const _

private theorem integral_finset (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ)) (I : Finset ℕ) :
    (∮ z in C(0,ρ), ∑ i ∈ I, term Ψ i z) =
      ∑ i ∈ I, (∮ z in C(0,ρ), term Ψ i z) := by
  induction I using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert i I hi ih =>
    have hc : ContinuousOn (fun z => ∑ j ∈ I, term Ψ j z) (sphere (0:ℂ) ρ) :=
      continuousOn_finsetSum _ (fun j _ => term_continuous hr ha j)
    simp_rw [Finset.sum_insert hi]
    rw [circleIntegral.integral_add ((term_continuous hr ha i).circleIntegrable hr.le)
      (hc.circleIntegrable hr.le), ih]

private theorem ratio_bound (hr : 0 < ρ)
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4) {z : ℂ} (hz : z ∈ sphere (0:ℂ) ρ) :
    ‖Ψ z / z‖ ≤ 1/4 := by
  have he : ‖z‖ = ρ := by simpa only [mem_sphere,dist_zero_right] using hz
  rw [norm_div, he, div_le_iff₀ hr]
  linarith [hb z (sphere_subset_closedBall hz)]

private theorem term_bound (hr : 0 < ρ)
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (i : ℕ) (z : ℂ) (hz : z ∈ sphere (0:ℂ) ρ) :
    ‖term Ψ i z‖ ≤ (1/4:ℝ) ^ i := by
  have he : ‖(i:ℂ)+1‖ = (i:ℝ)+1 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)
  rw [term, norm_div, he, norm_pow]
  refine (div_le_self (by positivity) (by simp)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (ratio_bound hr hb hz) _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i))

private def logIntegral (Ψ : ℂ → ℂ) (ρ : ℝ) : ℂ :=
  ∮ z in C(0,ρ), -Complex.log (1 - Ψ z / z)

private theorem hasSum_coeff_integral (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4) :
    HasSum (fun i : ℕ => (2*π*Complex.I) *
      (Singularity.coeff (fun z => Ψ z ^ (i+1)) 0 i / ((i:ℂ)+1))) (logIntegral Ψ ρ) := by
  have ht := tendstoUniformlyOn_tsum
    (summable_geometric_of_lt_one (show 0 ≤ (1/4:ℝ) by norm_num) (by norm_num))
    (term_bound hr hb)
  have he : EqOn (fun z => ∑' i, term Ψ i z)
      (fun z => -Complex.log (1 - Ψ z / z)) (sphere (0:ℂ) ρ) :=
    fun _ hz => (Complex.hasSum_taylorSeries_neg_log'
      ((ratio_bound hr hb hz).trans_lt (by norm_num))).tsum_eq
  have hc : ∀ᶠ I : Finset ℕ in atTop,
      ContinuousOn (fun z => ∑ j ∈ I, term Ψ j z) (sphere (0:ℂ) ρ) :=
    Eventually.of_forall (fun _ => continuousOn_finsetSum _ (fun j _ => term_continuous hr ha j))
  have hl := (ht.congr_right he).tendsto_circleIntegral_of_continuousOn hr.le hc
  simp_rw [integral_finset hr ha, term_integral hr ha] at hl
  exact hl

private theorem logIntegral_const (hr : 0 < ρ)
    (hw : ‖w‖ ≤ ρ/4) :
    logIntegral (fun _ => w) ρ = (2*π*Complex.I) * w := by
  have h := hasSum_coeff_integral hr (Ψ := fun _ => w)
    (fun _ _ => analyticAt_const) (fun _ _ => hw)
  refine h.unique ((hasSum_ite_eq (0:ℕ) ((2*π*Complex.I) * w)).congr_fun ?_)
  intro i
  by_cases hi : i = 0 <;> simp [hi, Singularity.coeff, iteratedDeriv_const]

private theorem dslope_bound (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (hw : ‖w‖ ≤ ρ/4) {y : ℂ} (hy : y ∈ closedBall (0:ℂ) ρ) :
    ‖dslope Ψ w y‖ ≤ 2/3 := by
  have hc := (ha.dslope w).differentiableOn.diffContOnCl_ball (Subset.refl _)
  rw [← closure_ball (0:ℂ) hr.ne'] at hy
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc _ hy
  rw [frontier_ball 0 hr.ne']
  intro z hz
  have he : ‖z‖ = ρ := by simpa only [mem_sphere,dist_zero_right] using hz
  have hn : z ≠ w := by rintro rfl; linarith
  have hwρ : w ∈ closedBall (0:ℂ) ρ := by
    rw [mem_closedBall,dist_zero_right]
    linarith
  rw [dslope_of_ne _ hn, slope_def_field, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
  linarith [norm_sub_le (Ψ z) (Ψ w), norm_sub_norm_le z w, hb w hwρ,
    hb z (sphere_subset_closedBall hz)]

private theorem log_mul_right {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a*b) = Complex.log a + Complex.log b := by
  apply Complex.log_mul (Complex.ne_zero_of_re_pos ha) (Complex.ne_zero_of_re_pos hb)
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  exact ⟨by linarith, by linarith⟩

private theorem pos_sub {a : ℂ} (ha : ‖a‖ < 1) : 0 < (1-a).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm a).trans_lt ha)

private theorem logIntegral_eq (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (hw : ‖w‖ ≤ ρ/4) (hfix : Ψ w = w) :
    logIntegral Ψ ρ = logIntegral (fun _ => w) ρ := by
  have hp : ∀ z ∈ closedBall (0:ℂ) ρ, 0 < (1 - dslope Ψ w z).re :=
    fun _ hz => pos_sub ((dslope_bound hr ha hb hw hz).trans_lt (by norm_num))
  have hd : DifferentiableOn ℂ (fun z => Complex.log (1 - dslope Ψ w z))
      (closedBall (0:ℂ) ρ) :=
    ((ha.dslope w).differentiableOn.const_sub 1).clog
      (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inl (hp z hz)))
  have he : ∀ z ∈ sphere (0:ℂ) ρ, 0 < (1 - w/z).re :=
    fun _ hz => pos_sub ((ratio_bound hr (Ψ := fun _ => w)
      (fun _ _ => hw) hz).trans_lt (by norm_num))
  have hc : ContinuousOn (fun z => -Complex.log (1 - w/z)) (sphere (0:ℂ) ρ) :=
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun _ hz => ne_of_mem_sphere hz hr.ne'))).clog
        (fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inl (he z hz)))).neg
  unfold logIntegral
  calc
    _ = ∮ z in C(0,ρ), -Complex.log (1 - w/z) - Complex.log (1 - dslope Ψ w z) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hn : z ≠ w := by
        have hh : ‖z‖ = ρ := by simpa only [mem_sphere,dist_zero_right] using hz
        rintro rfl
        linarith
      have hmul : 1 - Ψ z / z = (1 - w/z) * (1 - dslope Ψ w z) := by
        rw [dslope_of_ne _ hn, slope_def_field, hfix]
        have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
        field_simp
        ring
      dsimp only
      rw [hmul, log_mul_right (he z hz) (hp z (sphere_subset_closedBall hz))]
      ring
    _ = _ := by
      rw [circleIntegral.integral_sub (hc.circleIntegrable hr.le)
        ((hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le),
        DiffContOnCl.circleIntegral_eq_zero hr.le (hd.diffContOnCl_ball (Subset.refl _)),
        sub_zero]

/-- `lem:cal`. Lagrange inversion for a disk mapped into its concentric
quarter disk. No derivative bound or separate uniqueness premise is needed. -/
theorem lagrange_inversion (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (hw : w ∈ closedBall (0:ℂ) ρ) (hfix : Ψ w = w) :
    HasSum (fun i : ℕ => Singularity.coeff (fun z => Ψ z ^ (i+1)) 0 i / ((i:ℂ)+1)) w := by
  have hw' : ‖w‖ ≤ ρ/4 := hfix ▸ hb w hw
  have h := hasSum_coeff_integral hr ha hb
  have hn : (2*(π:ℂ)*Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [logIntegral_eq hr ha hb hw' hfix, logIntegral_const hr hw'] at h
  simpa only [inv_mul_cancel_left₀ hn] using h.mul_left (2*(π:ℂ)*Complex.I)⁻¹

private theorem map_lipschitz (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (hw : ‖w‖ ≤ ρ/4) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) ρ) :
    dist (Ψ z) (Ψ w) ≤ 2/3 * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul_dslope, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (dslope_bound hr ha hb hw hz) (norm_nonneg _)

/-- `lem:cal`. The error from replacing the fixed point by an approximate
solution is bounded by three times the residual on the entire disk. -/
theorem lagrange_error (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4)
    (hw : w ∈ closedBall (0:ℂ) ρ) (hfix : Ψ w = w)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) ρ) :
    ‖z-w‖ ≤ 3 * ‖z - Ψ z‖ := by
  have hw' : ‖w‖ ≤ ρ/4 := hfix ▸ hb w hw
  have h := map_lipschitz hr ha hb hw' hz
  rw [hfix] at h
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith [dist_triangle z (Ψ z) w]

/-- `lem:cal`. A unique fixed point exists in the disk. The maximum principle
for the divided difference gives a contraction on the smaller disk. -/
theorem lagrange_fixedPoint (hr : 0 < ρ)
    (ha : AnalyticOnNhd ℂ Ψ (closedBall (0:ℂ) ρ))
    (hb : ∀ z ∈ closedBall (0:ℂ) ρ, ‖Ψ z‖ ≤ ρ/4) :
    ∃! w : ℂ, w ∈ closedBall (0:ℂ) ρ ∧ Ψ w = w := by
  let S := closedBall (0:ℂ) (ρ/4)
  have hs : S ⊆ closedBall (0:ℂ) ρ := closedBall_subset_closedBall (by linarith)
  have hm : MapsTo Ψ S S := by
    intro z hz
    simpa only [S,mem_closedBall,dist_zero_right] using hb z (hs hz)
  have hc : ContractingWith ⟨2/3,by norm_num⟩ (hm.restrict Ψ S S) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (2/3:ℝ) < 1
      norm_num
    · intro x y
      have hy : ‖y.val‖ ≤ ρ/4 := by
        simpa only [S,mem_closedBall,dist_zero_right] using y.property
      exact map_lipschitz hr ha hb hy (hs x.property)
  have hz : (0:ℂ) ∈ S := mem_closedBall_self (by positivity)
  obtain ⟨w,hw,hf,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    hz (edist_ne_top _ _)
  refine ⟨w,⟨hs hw,hf⟩,?_⟩
  rintro z ⟨hz',hf'⟩
  exact (lagrange_inversion hr ha hb hz' hf').unique (lagrange_inversion hr ha hb (hs hw) hf)

end CLRT.Laplace
