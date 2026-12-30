module

public import CLRT.PoleCalibrationTaylor
public import CLRT.SingularityPositiveDef
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Parameter-dependent derivatives in the calibration expansion

The triangular kernels in `lem:cal` have two complex arguments.
Continuity on compact products and analyticity in each variable
suffice for the mixed coefficient estimates.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace CLRT.Laplace

/-- Continuity on the product and holomorphy of both sections. -/
structure Regular (U V : Set ℂ) (f : ℂ → ℂ → ℂ) : Prop where
  first : IsOpen U
  second : IsOpen V
  continuous : ContinuousOn (Function.uncurry f) (U ×ˢ V)
  left : ∀ y ∈ V, AnalyticOnNhd ℂ (fun x => f x y) U
  right : ∀ x ∈ U, AnalyticOnNhd ℂ (f x) V

variable {U V : Set ℂ} {f : ℂ → ℂ → ℂ}

theorem Regular.swap (hf : Regular U V f) : Regular V U (fun x y => f y x) :=
  ⟨hf.second,hf.first,hf.continuous.comp continuous_swap.continuousOn
    (fun _ hp => ⟨hp.2,hp.1⟩),hf.right,hf.left⟩

private def quotient (f : ℂ → ℂ → ℂ) (t : ℂ) (p : ℂ × ℂ) :=
  (f p.1 (p.2+t) - f p.1 p.2) / t

private theorem quotient_bound {K : ℝ} {x y t : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ (f x) (closedBall y r))
    (hb : ∀ v ∈ closedBall y r, ‖f x v‖ ≤ K) (ht : t ≠ 0) (hn : ‖t‖ ≤ r) :
    dist (deriv (f x) y) (quotient f t (x,y)) ≤ 4*K/r^2 * ‖t‖ := by
  have hp := (Scale.pole_taylor hr hd hb).2 (y+t)
    (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]; exact hn)
  rw [add_sub_cancel_left] at hp
  rw [dist_comm,dist_eq_norm,quotient]
  dsimp only
  rw [div_sub' ht,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht),mul_assoc,← sq]
  exact hp

private theorem quotient_uniform (hf : Regular U V f)
    {K : Set ℂ} (hk : IsCompact K) (hK : K ⊆ U) {r : ℝ} {y : ℂ}
    (hr : 0 < r) (hy : closedBall y (2*r) ⊆ V) :
    TendstoUniformlyOn (quotient f) (fun p => deriv (f p.1) p.2)
      (𝓝[≠] 0) (K ×ˢ closedBall y r) := by
  obtain ⟨B,hB⟩ := (hk.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (hf.continuous.mono (Set.prod_mono hK hy))
  have ht : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℂ => 4*B/r^2 * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero.comp ht).const_mul (4*B/r^2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,ht.eventually (closedBall_mem_nhds 0 hr),
    hu.eventually (gt_mem_nhds hε)] with t ht₀ ht₁ ht₂
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  have hs : closedBall z r ⊆ closedBall y (2*r) := by
    rw [mem_closedBall] at hz
    exact closedBall_subset_closedBall' (by linarith)
  refine lt_of_le_of_lt (quotient_bound hr ((hf.right x (hK hx)).differentiableOn.mono
    (hs.trans hy)) (fun v hv => hB (x,v) ⟨hx,hs hv⟩) ht₀ ?_) ht₂
  simpa using ht₁

private theorem small_disk {z : ℂ} (ho : IsOpen V) (hz : z ∈ V) :
    ∃ r : ℝ, 0 < r ∧ closedBall z (2*r) ⊆ V := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  exact ⟨r/2,by positivity,by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

private theorem joint_deriv (hf : Regular U V f) :
    ContinuousOn (fun p => deriv (f p.1) p.2) (U ×ˢ V) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨s,hs,hx'⟩ := nhds_basis_closedBall.mem_iff.mp (hf.first.mem_nhds hx)
  obtain ⟨r,hr,hy'⟩ := small_disk hf.second hy
  have hu := quotient_uniform hf (isCompact_closedBall _ _) hx' hr hy'
  apply ContinuousAt.continuousWithinAt
  refine ContinuousOn.continuousAt (hu.continuousOn ?_)
    (prod_mem_nhds (closedBall_mem_nhds x hs) (closedBall_mem_nhds y hr))
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0:ℂ) hr)] with t ht
  have hsub : closedBall y r ⊆ V := (closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans hy'
  refine ContinuousOn.div_const ((hf.continuous.comp (g := Function.uncurry f)
    (f := fun p : ℂ × ℂ => (p.1,p.2+t)) (by fun_prop) ?_).sub
    (hf.continuous.mono (Set.prod_mono hx' hsub))) _
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  refine ⟨hx' hu,hy' ?_⟩
  have hn : ‖t‖ ≤ r := by simpa using ht
  rw [mem_closedBall] at hv
  change dist (v+t) y ≤ 2*r
  exact (dist_triangle _ v _).trans (by rw [dist_eq_norm (v+t),add_sub_cancel_left]; linarith)

private theorem analytic_deriv (hf : Regular U V f) {y : ℂ} (hy : y ∈ V) :
    AnalyticOnNhd ℂ (fun x => deriv (f x) y) U := by
  intro x hx
  obtain ⟨s,hs,hx'⟩ := nhds_basis_closedBall.mem_iff.mp (hf.first.mem_nhds hx)
  obtain ⟨r,hr,hy'⟩ := small_disk hf.second hy
  have hu := quotient_uniform hf (isCompact_closedBall _ _) hx' hr hy'
  have hv : TendstoUniformlyOn (fun t z => quotient f t (z,y))
      (fun z => deriv (f z) y) (𝓝[≠] 0) (ball x s) :=
    (hu.comp (fun z => (z,y))).mono (fun _ hz => ⟨ball_subset_closedBall hz,
      mem_closedBall_self hr.le⟩)
  apply DifferentiableOn.analyticAt _ (ball_mem_nhds x hs)
  refine hv.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
  have ht : Tendsto (fun t : ℂ => y+t) (𝓝[≠] 0) (𝓝 y) := by
    simpa only [add_zero,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ) (a := (0:ℂ)))).const_add y
  filter_upwards [ht.eventually (hf.second.mem_nhds hy)] with t ht'
  exact (((hf.left _ ht').differentiableOn.sub (hf.left _ hy).differentiableOn).div_const
    t).mono (ball_subset_closedBall.trans hx')

theorem Regular.deriv (hf : Regular U V f) :
    Regular U V (fun x => _root_.deriv (f x)) :=
  ⟨hf.first,hf.second,joint_deriv hf,fun _ hy => analytic_deriv hf hy,
    fun _ hx _ hy => (hf.right _ hx _ hy).deriv⟩

/-- `lem:cal`. The time derivatives of the beta average retain
analytic dependence on the trial cutoff. -/
theorem Regular.iterated (hf : Regular U V f) (n : ℕ) :
    Regular U V (fun x => iteratedDeriv n (f x)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv

theorem Regular.mul {g : ℂ → ℂ → ℂ} (hf : Regular U V f) (hg : Regular U V g) :
    Regular U V (fun x y => f x y * g x y) :=
  ⟨hf.first,hf.second,hf.continuous.mul hg.continuous,
    fun y hy => (hf.left y hy).mul (hg.left y hy),
    fun x hx => (hf.right x hx).mul (hg.right x hx)⟩

theorem Regular.div {g : ℂ → ℂ → ℂ} (hf : Regular U V f) (hg : Regular U V g)
    (hn : ∀ x ∈ U, ∀ y ∈ V, g x y ≠ 0) :
    Regular U V (fun x y => f x y / g x y) :=
  ⟨hf.first,hf.second,hf.continuous.div hg.continuous (fun _ hp => hn _ hp.1 _ hp.2),
    fun y hy x hx => (hf.left y hy x hx).div (hg.left y hy x hx) (hn x hx y hy),
    fun x hx y hy => (hf.right x hx y hy).div (hg.right x hx y hy) (hn x hx y hy)⟩

theorem Regular.mono {U' V' : Set ℂ} (hf : Regular U V f) (hu : IsOpen U')
    (hv : IsOpen V') (hu' : U' ⊆ U) (hv' : V' ⊆ V) : Regular U' V' f :=
  ⟨hu,hv,hf.continuous.mono (Set.prod_mono hu' hv'),
    fun y hy => (hf.left y (hv' hy)).mono hu',
    fun x hx => (hf.right x (hu' hx)).mono hv'⟩

end CLRT.Laplace
