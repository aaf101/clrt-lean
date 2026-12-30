module

public import CLRT.PoleCalibrationTaylor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Local uniform convergence of a Volterra divided difference

Near zero a Taylor bound on one disk controls all slope errors for
parameters ranging over a compact subset. The same estimate includes
the derivative value assigned at zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
namespace CLRT.Volterra

/-- The continuous divided difference that extracts the nonsingular
part H of the first kernel of `eq:volterra`. -/
def divided (f : ℂ → ℂ → ℝ → ℂ) (z y : ℂ) (t : ℝ) : ℂ :=
  dslope (fun v => f z v t) 0 y

theorem divided_nonzero (f : ℂ → ℂ → ℝ → ℂ) (z y : ℂ) (t : ℝ) (hy : y ≠ 0) :
    divided f z y t = (f z y t - f z 0 t) / y := by
  rw [divided,dslope_of_ne _ hy,slope_def_field,sub_zero]

theorem recover_divided (f : ℂ → ℂ → ℝ → ℂ) (z y : ℂ) (t : ℝ) :
    f z 0 t + y * divided f z y t = f z y t := by
  have h := sub_smul_dslope (fun v => f z v t) 0 y
  rw [sub_zero,smul_eq_mul] at h
  rw [divided,h,add_sub_cancel]

variable {U V : Set ℂ} {f : ℂ → ℂ → ℝ → ℂ}

private theorem divided_error {g : ℂ → ℂ} {r B : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (closedBall 0 r))
    (hb : ∀ y ∈ closedBall (0:ℂ) r, ‖g y‖ ≤ B)
    (y : ℂ) (hy : y ∈ closedBall (0:ℂ) r) :
    dist (dslope g 0 0) (dslope g 0 y) ≤ (4*B/r^2) * ‖y‖ := by
  by_cases hn : y = 0
  · simp [hn]
  rw [dist_comm,dist_eq_norm,dslope_same]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  rw [← norm_mul,mul_sub,← smul_eq_mul y (dslope _ _ _),
    show y • dslope g 0 y = g y - g 0 by simpa only [sub_zero] using sub_smul_dslope g 0 y]
  simpa only [sub_zero,sq,mul_left_comm ‖y‖] using
    (Scale.pole_taylor hr hg hb).2 y hy

/-- `lem:flat`. Uniform control up to the diagonal y = 0 on any
compact subset of the holomorphic parameter domain. -/
theorem divided_limit (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V)
    {K : Set ℂ} (hK : IsCompact K) (hk : K ⊆ U)
    {ι : Type*} {p : Filter ι} {v : ι → ℂ} (hv : Tendsto v p (𝓝 0)) :
    TendstoUniformlyOn (fun i q => divided f q.1 (v i) q.2)
      (fun q => divided f q.1 0 q.2) p (K ×ˢ Icc 0 1) := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds h0)
  have hsub : (K ×ˢ closedBall 0 r ×ˢ Icc (0:ℝ) 1) ⊆ U ×ˢ V ×ˢ Icc 0 1 :=
    fun _ hp => ⟨hk hp.1,hr' hp.2.1,hp.2.2⟩
  obtain ⟨B,hB⟩ := (hK.prod ((isCompact_closedBall 0 r).prod isCompact_Icc)
    ).exists_bound_of_continuousOn (hc.mono hsub)
  have ht : Tendsto (fun i => (4*B/r^2) * ‖v i‖) p (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_norm_zero.comp hv).const_mul (4*B/r^2)
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hε),hv.eventually (closedBall_mem_nhds 0 hr)]
    with i hi hvi
  intro q hq
  have hd := (hy q.1 (hk hq.1) q.2 hq.2).differentiableOn.mono hr'
  exact (divided_error hr hd (fun y h => hB (q.1,y,q.2) ⟨hq.1,h,hq.2⟩)
    (v i) hvi).trans_lt hi

theorem divided_zero_continuous (hV : IsOpen V) (h0 : (0:ℂ) ∈ V)
    (hc : ContinuousOn (fun p : ℂ × ℂ × ℝ => f p.1 p.2.1 p.2.2)
      (U ×ˢ V ×ˢ Icc 0 1))
    (hy : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, AnalyticOnNhd ℂ (fun y => f z y t) V)
    {K : Set ℂ} (hK : IsCompact K) (hk : K ⊆ U) :
    ContinuousOn (fun q => divided f q.1 0 q.2) (K ×ˢ Icc 0 1) := by
  have ht : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply (divided_limit hV h0 hc hy hK hk ht).continuousOn
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually (hV.mem_nhds h0)] with y hn hy'
  have h (v : ℂ) (hv : v ∈ V) :
      ContinuousOn (fun q => f q.1 v q.2) (K ×ˢ Icc 0 1) :=
    hc.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      (fun _ hq => ⟨hk hq.1,hv,hq.2⟩)
  simp only [id_eq,divided_nonzero f _ y _ (show y ≠ 0 from hn)]
  exact ((h y hy').sub (h 0 h0)).div_const _

end CLRT.Volterra
